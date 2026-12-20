import VarLen

/-!
Arbitrary positive return lengths. A digit/carry certificate can be
concatenated with either of two return words. The first different digit
is exactly at the end of the common block prefix.
-/
namespace Cantor.Walk

private abbrev Track := Nat → Nat × Nat

private def EdgeAt (M : Nat) (f : Track) (i : Nat) : Prop :=
  Carry M (f i).1 (f i).2 (f (i+1)).1

private structure Segment (M c d k : Nat) (f : Track) : Prop where
  start : (f 0).1 = c
  stop : (f k).1 = d
  valid : ∀ i, i < k → EdgeAt M f i

variable {M c d k l x : Nat}

/-- Extract both the carries and the digits of a word certificate,
preserving its stated length and every input digit. -/
private theorem unpack (p : Returns.Path M c d k x) :
    ∃ f : Track, Segment M c d k f ∧ ∀ i, i < k → (f i).2 = x / 3^i % 3 := by
  induction k generalizing c x with
  | zero =>
    obtain ⟨hx,y,hy,eq⟩ := p
    simp [Word] at hx hy
    simp [hx,hy] at eq
    exact ⟨fun _ => (c,x%3),⟨rfl,eq,by omega⟩,by omega⟩
  | succ k ih =>
    obtain ⟨hx,y,hy,eq⟩ := p
    rw [Word] at hx hy
    rw [Nat.pow_succ', Nat.mul_assoc] at eq
    have t := congrArg (M * ·) (Nat.div_add_mod x 3)
    dsimp only at t
    rw [Nat.mul_add,Nat.mul_left_comm M 3] at t
    let w := (M*(x%3)+c)/3
    have e : Carry M c (x%3) w := ⟨hx.2, y%3, hy.2, by unfold w; omega⟩
    have q : Returns.Path M w d k (x/3) := ⟨hx.1,y/3,hy.1,by unfold w; omega⟩
    obtain ⟨f,s,digits⟩ := ih q
    refine ⟨fun n => Nat.casesOn n (c,x%3) f,⟨rfl,s.stop,?_⟩,?_⟩
    · rintro (_|i) hi
      · change Carry M c (x%3) (f 0).1
        rwa [s.start]
      · exact s.valid i (by omega)
    · rintro (_|i) hi
      · change x%3 = _; simp
      · change (f i).2 = _
        rw [digits i (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ']

private def prepend (f : Track) (k : Nat) (g : Track) : Track :=
  fun i => if i < k then f i else g (i-k)

private theorem follow {f g : Track} (s : Segment M c d k f) (h : (g 0).1 = d)
    (v : ∀ i, EdgeAt M g i) :
    (prepend f k g 0).1 = c ∧ ∀ i, EdgeAt M (prepend f k g) i := by
  constructor
  · cases k with
    | zero => simpa [prepend, h, ← s.stop] using s.start
    | succ k => simpa [prepend] using s.start
  intro i
  unfold EdgeAt prepend
  by_cases a : i < k
  · rw [if_pos a]
    by_cases b : i+1 < k
    · rw [if_pos b]; exact s.valid i a
    · rw [if_neg b, show i+1-k=0 by omega, h, ← s.stop, show k=i+1 by omega]
      exact s.valid i a
  · rw [if_neg a, if_neg (by omega : ¬ i+1<k), show i+1-k = i-k+1 by omega]
    exact v _

private abbrev Bits := Nat → Bool
private def rest (t : Bits) : Bits := fun i => t (i+1)

private theorem len_rest (a b : Nat) (t : Bits) (n : Nat) :
    len a b t (n+1) = (if t 0 then a else b) + len a b (rest t) n := by
  induction n with
  | zero => simp [len]
  | succ n ih =>
    rw [len,ih]
    conv => rhs; rw [len]
    rw [Nat.add_assoc]; rfl

private def play (w : Bool → Nat) (pos : ∀ i, 0 < w i) (f : Bool → Track)
    (t : Bits) (i : Nat) : Nat × Nat :=
  if i < w (t 0) then f (t 0) i else
    play w pos f (rest t) (i-w (t 0))
termination_by i
decreasing_by have := pos (t 0); omega

private theorem play_at (w : Bool → Nat) (pos : ∀ i, 0 < w i) (f : Bool → Track)
    (t : Bits) (i : Nat) :
    play w pos f t i = if i < w (t 0) then f (t 0) i else
    play w pos f (rest t) (i-w (t 0)) := by rw [play]

private theorem play_ok {w : Bool → Nat} {f : Bool → Track}
    (pos : ∀ i, 0 < w i) (p : ∀ i, Segment M c c (w i) (f i)) (t : Bits) :
    (play w pos f t 0).1 = c ∧ ∀ i, EdgeAt M (play w pos f t) i := by
  have first (u : Bits) : (play w pos f u 0).1 = c := by
    rw [play,if_pos (pos _)]
    exact (p _).start
  refine ⟨first _,?_⟩
  intro i
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    have h := pos (t 0)
    unfold EdgeAt
    rw [play_at w pos f t i, play_at w pos f t (i+1)]
    by_cases a : i < w (t 0)
    · rw [if_pos a]
      by_cases b : i+1 < w (t 0)
      · rw [if_pos b]; exact (p _).valid i a
      · rw [if_neg b,show i+1-w (t 0)=0 by omega,first,←(p (t 0)).stop]
        have e := (p _).valid i a
        unfold EdgeAt at e
        rwa [show i+1=w (t 0) by omega] at e
    · rw [if_neg a,if_neg (by omega : ¬ i+1 < w (t 0)),
          show i+1-w (t 0)=i-w (t 0)+1 by omega]
      exact ih _ (by omega) _

private def Differ (f g : Track) (i : Nat) : Prop :=
  (∀ j, j < i → (f j).2 = (g j).2) ∧ (f i).2 ≠ (g i).2

private theorem differ_prepend {f g : Track} {i : Nat} (h : Differ f g i)
    (u : Track) (k : Nat) : Differ (prepend u k f) (prepend u k g) (k+i) := by
  constructor
  · intro j hj
    by_cases b : j < k
    · simp [prepend,b]
    · simp only [prepend,if_neg b]
      exact h.1 _ (by omega)
  · simpa only [prepend,if_neg (by omega : ¬ k+i < k), Nat.add_sub_cancel_left] using h.2

private theorem play_differ {a b : Nat} {w : Bool → Nat} {f : Bool → Track}
    (pos : ∀ i, 0 < w i) (hw : ∀ i, w i = if i then a else b)
    (sep : (f true 0).2 ≠ (f false 0).2)
    (t u : Bits) (n : Nat) (same : ∀ j, j<n → t j=u j) (diff : t n ≠ u n) :
    Differ (play w pos f t) (play w pos f u) (len a b t n) := by
  induction n generalizing t u with
  | zero =>
    rw [len]
    refine ⟨by omega,?_⟩
    rw [play_at w pos f t 0,play_at w pos f u 0,if_pos (pos _),if_pos (pos _)]
    cases ht : t 0 <;> cases hu : u 0 <;> simp [ht,hu,sep,Ne.symm sep] at diff ⊢
  | succ n ih =>
    have e (v : Bits) :
        play w pos f v = prepend (f (v 0)) (w (v 0)) (play w pos f (rest v)) :=
      funext (play_at w pos f v)
    have h := ih (rest t) (rest u) (fun j hj => same (j+1) (by omega)) diff
    rw [e t,e u,← same 0 (by omega),len_rest,← hw]
    exact differ_prepend h _ _

/-- The ordinary digit at position i of an infinite concatenation.
A true address bit selects the word of value X and length a. -/
def repeatWords (a b X Y : Nat) (ha : 0 < a) (hb : 0 < b) (t : Nat → Bool) (i : Nat) : Nat :=
  if i < (if t 0 then a else b) then (if t 0 then X else Y) / 3^i % 3
  else repeatWords a b X Y ha hb (fun j => t (j+1)) (i - (if t 0 then a else b))
termination_by i
decreasing_by cases h : t 0 <;> simp [h] at * <;> omega

/-- Prefix the fixed entry word E of length l to the return words. -/
def joined (l a b E X Y : Nat) (ha : 0 < a) (hb : 0 < b)
    (t : Nat → Bool) : Stream := fun i =>
  if i < l then E / 3^i % 3 else repeatWords a b X Y ha hb t (i-l)

theorem fixed_code {M c l a b E X Y : Nat}
    (entry : Returns.Path M 0 c l E) (xp : Returns.Path M c c a X)
    (yp : Returns.Path M c c b Y) (ex : X%3=0) (ey : Y%3=1)
    (ha : 0 < a) (hb : 0 < b) :
    let F := joined l a b E X Y ha hb
    (∀ t, Admitted M (F t)) ∧ ∀ t u n, (∀ j, j<n → t j=u j) → t n≠u n →
        (∀ j, j<l+len a b t n → F t j=F u j) ∧ F t (l+len a b t n)≠F u (l+len a b t n) := by
  obtain ⟨e,he,de⟩ := unpack entry
  obtain ⟨x,hx,dx⟩ := unpack xp
  obtain ⟨y,hy,dy⟩ := unpack yp
  let w := fun i : Bool => if i then a else b
  let f := fun i : Bool => if i then x else y
  have pos : ∀ i, 0 < w i := by rintro (_|_) <;> first | exact ha | exact hb
  have p : ∀ i, Segment M c c (w i) (f i) := by
    rintro (_|_) <;> first | exact hx | exact hy
  let run := fun t => prepend e l (play w pos f t)
  have readplay (t : Bits) (i : Nat) :
      repeatWords a b X Y ha hb t i = (play w pos f t i).2 := by
    induction i using Nat.strongRecOn generalizing t with
    | ind i ih =>
      rw [repeatWords,play_at w pos f t i]
      by_cases h : i < w (t 0)
      · rw [if_pos h,if_pos h]
        cases ht : t 0
        · exact (dy i (by simpa [w,ht] using h)).symm
        · exact (dx i (by simpa [w,ht] using h)).symm
      · rw [if_neg h,if_neg h]
        exact ih (i-w (t 0)) (by have := pos (t 0); omega) (rest t)
  have sameF : joined l a b E X Y ha hb = fun t i => (run t i).2 := by
    funext t i
    unfold joined run prepend
    split
    · exact (de _ ‹_›).symm
    · exact readplay _ _
  dsimp only
  rw [sameF]
  constructor
  · intro t
    obtain ⟨start,valid⟩ := play_ok pos p t
    obtain ⟨head,edges⟩ := follow he start valid
    exact admitted_iff_carry.mpr ⟨fun i => (run t i).1,head,edges⟩
  · intro t u n same diff
    have sep : (f true 0).2 ≠ (f false 0).2 := by
      change (x 0).2 ≠ (y 0).2
      simp [dx 0 ha, dy 0 hb, ex, ey]
    exact differ_prepend (play_differ pos (fun _ => rfl) sep t u n same diff) e l

/-- Two return certificates of arbitrary positive lengths encode all
binary streams. A first difference in block n occurs exactly after the
entry word and the total length of the n common preceding blocks. -/
theorem variable_code {M c l a b : Nat}
    (h : Returns.Returns M c l a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ F : (Nat → Bool) → Stream, (∀ t, Admitted M (F t)) ∧
      ∀ t u n, (∀ j, j<n → t j=u j) → t n≠u n →
        (∀ j, j<l+len a b t n → F t j=F u j) ∧ F t (l+len a b t n)≠F u (l+len a b t n) := by
  obtain ⟨⟨E,entry⟩,⟨X,ex,xp⟩,⟨Y,ey,yp⟩⟩ := h
  exact ⟨joined l a b E X Y ha hb, fixed_code entry xp yp ex ey ha hb⟩

end Cantor.Walk
