import Streams

/-! A positive branching certificate gives an embedding of the full binary
shift into the 3-adic input strings. Equal block lengths come from the two
orders of the same pair of loops. The first differing index scales affinely. -/
namespace Cantor.Walk

private structure Tape where
  v : Stream
  u : Stream

private def Valid (M : Nat) (t : Tape) (i : Nat) : Prop :=
  Carry M (t.v i) (t.u i) (t.v (i+1))

private structure Fits (M c d k : Nat) (t : Tape) : Prop where
  start : t.v 0 = c
  stop : t.v k = d
  ok : ∀ i, i < k → Valid M t i

private def join (t : Tape) (k : Nat) (s : Tape) : Tape :=
  ⟨fun i => if i < k then t.v i else s.v (i-k),
   fun i => if i < k then t.u i else s.u (i-k)⟩

variable {M c d e k l a : Nat} {t s : Tape}

private theorem join_first (h : Fits M c d k t) (h' : s.v 0 = d) :
    (join t k s).v 0 = c := by
  by_cases hk : 0 < k
  · simpa only [join, if_pos hk] using h.start
  have he : k = 0 := by omega
  subst k
  simp [join,h',←h.stop,h.start]

private theorem join_left (h : Fits M c d k t) (h' : s.v 0 = d)
    {i : Nat} (hi : i < k) : Valid M (join t k s) i := by
  have e := h.ok i hi
  simp only [Valid,join,if_pos hi]
  by_cases hlt : i+1 < k
  · rw [if_pos hlt]; exact e
  rw [if_neg hlt, show i+1-k=0 by omega, h', ← h.stop, show k=i+1 by omega]
  exact e

private theorem join_right (t : Tape) (k : Nat) {i : Nat} (hi : k ≤ i)
    (e : Valid M s (i-k)) : Valid M (join t k s) i := by
  simp only [Valid,join,if_neg (by omega : ¬ i < k),
    if_neg (by omega : ¬ i+1 < k), show i+1-k=i-k+1 by omega]
  exact e

private theorem fits_join (h : Fits M c d k t) (h' : Fits M d e l s) :
    Fits M c e (k+l) (join t k s) := by
  refine ⟨join_first h h'.start, ?_, ?_⟩
  · simp [join, show ¬k+l < k by omega, show k+l-k=l by omega, h'.stop]
  · intro i hi
    by_cases hlt : i < k
    · exact join_left h h'.start hlt
    · exact join_right t k (by omega) (h'.ok _ (by omega))

private def single (c a d : Nat) : Tape :=
  ⟨fun i => if i=0 then c else d, fun _ => a⟩

private theorem fits_single (h : Carry M c a d) : Fits M c d 1 (single c a d) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  rw [show i=0 by omega]
  exact h

private theorem fits_path (h : Path (Carry M) c d) : ∃ k t, Fits M c d k t := by
  induction h with
  | refl => exact ⟨0,single c 0 c,rfl,rfl,by omega⟩
  | step _ e ih =>
    obtain ⟨k,t,h⟩ := ih
    exact ⟨_,_,fits_join h (fits_single e)⟩

private theorem fits_return (h : Return (Carry M) c a) :
    ∃ k t, 0 < k ∧ Fits M c c k t ∧ t.u 0 = a := by
  obtain ⟨w,e,p⟩ := h
  obtain ⟨k,t,ht⟩ := fits_path p
  exact ⟨_,_,Nat.add_pos_left (by decide : 0 < 1) k, fits_join (fits_single e) ht,rfl⟩

private theorem equal_loops (h : TwoReturns (Carry M) c) :
    ∃ k t s, 0 < k ∧ Fits M c c k t ∧ Fits M c c k s ∧ t.u 0 ≠ s.u 0 := by
  obtain ⟨a,b,ab,ha,hb⟩ := h
  obtain ⟨k,t,hk,ht,et⟩ := fits_return ha
  obtain ⟨l,s,hl,hs,es⟩ := fits_return hb
  refine ⟨k+l,join t k s,join s l t,by omega,fits_join ht hs,?_,?_⟩
  · rw [Nat.add_comm]; exact fits_join hs ht
  · simpa only [join,if_pos hk,if_pos hl,et,es] using ab

private def blocks (k : Nat) (f : Nat → Tape) : Tape :=
  ⟨fun i => (f (i/k)).v (i%k), fun i => (f (i/k)).u (i%k)⟩

private theorem read_block (k : Nat) (hk : 0 < k) (n i : Nat) (hi : i < k) :
    (k*n+i)/k=n ∧ (k*n+i)%k=i := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hi,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  exact ⟨rfl,rfl⟩

private theorem blocks_ok {f : Nat → Tape} (hk : 0 < k) (hf : ∀ n, Fits M c c k (f n))
    (i : Nat) : Valid M (blocks k f) i := by
  obtain ⟨n,j,hj,rfl⟩ : ∃ n j, j < k ∧ i = k*n+j :=
    ⟨i/k,i%k,Nat.mod_lt _ hk,(Nat.div_add_mod _ _).symm⟩
  obtain ⟨hd,hm⟩ := read_block k hk n j hj
  have ok := (hf n).ok j hj
  unfold Valid at ok
  simp only [Valid,blocks,hd,hm]
  by_cases hl : j+1 < k
  · obtain ⟨hd',hm'⟩ := read_block k hk n (j+1) hl
    rwa [Nat.add_assoc,hd',hm']
  · have eq : k*n+j+1 = k*(n+1)+0 := by rw [Nat.mul_succ]; omega
    obtain ⟨hd',hm'⟩ := read_block k hk (n+1) 0 hk
    rw [eq,hd',hm',(hf _).start,←(hf n).stop]
    rwa [show j+1=k by omega] at ok

private theorem blocks_admitted {f : Nat → Tape} (ht : Fits M 0 c l t)
    (hk : 0 < k) (hf : ∀ n, Fits M c c k (f n)) :
    Admitted M (join t l (blocks k f)).u := by
  have start : (blocks k f).v 0 = c := by simpa [blocks] using (hf 0).start
  refine admitted_iff_carry.mpr ⟨_,join_first ht start,?_⟩
  intro i
  by_cases hi : i < l
  · exact join_left ht start hi
  · exact join_right t l (by omega) (blocks_ok hk hf _)

/-- A full binary embedding with an exact formula for first disagreement.
If two addresses first differ at i, their ternary inputs first differ at l+k*i. -/
def BinaryCode (M : Nat) : Prop :=
  ∃ (l k : Nat) (F : (Nat → Bool) → Stream),
    0 < k ∧ (∀ b, Admitted M (F b)) ∧
    ∀ b b' i, (∀ j, j < i → b j = b' j) → b i ≠ b' i →
      (∀ j, j < l+k*i → F b j = F b' j) ∧ F b (l+k*i) ≠ F b' (l+k*i)

theorem binary_code (p : Path (Carry M) 0 c) (h : TwoReturns (Carry M) c) :
    BinaryCode M := by
  obtain ⟨l,t,ht⟩ := fits_path p
  obtain ⟨k,u,v,hk,hu,hv,ne⟩ := equal_loops h
  let f := fun (b : Nat → Bool) (n : Nat) => if b n then u else v
  refine ⟨l,k,fun b => (join t l (blocks k (f b))).u,hk,?_,?_⟩
  · intro b
    apply blocks_admitted ht hk
    intro n
    simp only [f]
    split <;> assumption
  · intro b b' i same diff
    constructor
    · intro j hj
      by_cases hl : j < l
      · simp only [join,if_pos hl]
      have hq : (j-l)/k < i := by
        rw [Nat.div_lt_iff_lt_mul hk,Nat.mul_comm i k]
        omega
      simp only [join,if_neg hl,blocks,f,same _ hq]
    · have hq := read_block k hk i 0 hk
      simp only [Nat.add_zero] at hq
      simp only [join,if_neg (by omega : ¬ l+k*i < l),Nat.add_sub_cancel_left,
        blocks,hq.1,hq.2,f]
      cases ha : b i <;> cases hb : b' i <;> simp [ha,hb,ne,Ne.symm ne] at diff ⊢

theorem family_binary_code (k : Nat) : BinaryCode (621*81^k-20) :=
  binary_code (family_two_returns k).1 (family_two_returns k).2

end Cantor.Walk
