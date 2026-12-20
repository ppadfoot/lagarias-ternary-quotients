import Coding

/-!
Kraft's inequality for countable covers pulled back along the two-loop code.
The finite sum statement uses only natural numbers. The proof of the required
finite subcover is included.
-/
namespace Cantor.Walk

abbrev Address := Nat → Bool

private def Agree (n : Nat) (u v : Address) := ∀ j, j < n → u j = v j

private def put (u : Address) (n : Nat) (b : Bool) : Address :=
  fun j => if j = n then b else u j

private theorem put_low (u : Address) (n : Nat) (b : Bool) : Agree n (put u n b) u :=
  fun j hj => if_neg (by omega)

private theorem put_old (u v : Address) (n r : Nat) (b : Bool) (h : r ≤ n) :
    Agree r (put u n b) v ↔ Agree r u v := by
  constructor <;> intro t j hj
  · rw [← put_low u n b j (by omega)]
    exact t _ hj
  · rw [put_low u n b j (by omega)]
    exact t _ hj

private theorem put_new (u v : Address) (n : Nat) (b : Bool) :
    Agree (n+1) (put u n b) v ↔ Agree n u v ∧ b = v n := by
  constructor
  · intro t
    refine ⟨(put_old _ _ n n b (Nat.le_refl _)).mp (fun j hj => t j (by omega)), ?_⟩
    simpa [put] using t n (Nat.lt_succ_self _)
  · rintro ⟨h,e⟩ j hj
    by_cases hlt : j < n
    · exact (put_low u n b _ hlt).trans (h _ hlt)
    · rw [show j=n by omega]
      simpa [put] using e

variable (c : Nat → Address) (r : Nat → Nat)

private def Covered (n : Nat) (u : Address) : Prop :=
  ∃ N, ∀ v, Agree n v u → ∃ i, i < N ∧ Agree (r i) v (c i)

private theorem covered_join (n : Nat) (u : Address)
    (a : Covered c r (n+1) (put u n false)) (b : Covered c r (n+1) (put u n true)) :
    Covered c r n u := by
  obtain ⟨A,hA⟩ := a
  obtain ⟨B,hB⟩ := b
  refine ⟨max A B, ?_⟩
  intro v hv
  have t : Agree (n+1) v (put u n (v n)) := by
    intro j hj
    by_cases e : j = n
    · simp [put,e]
    · exact (hv j (by omega)).trans (put_low _ _ _ j (by omega)).symm
  cases h : v n with
  | false =>
    rw [h] at t
    obtain ⟨i,hi,e⟩ := hA v t
    exact ⟨i,by omega,e⟩
  | true =>
    rw [h] at t
    obtain ⟨i,hi,e⟩ := hB v t
    exact ⟨i,by omega,e⟩

private theorem finite_cover (h : ∀ u, ∃ i, Agree (r i) u (c i)) :
    ∃ N, ∀ u, ∃ i, i < N ∧ Agree (r i) u (c i) := by
  let root : Address := fun _ => false
  by_cases ok : Covered c r 0 root
  · obtain ⟨N,hN⟩ := ok
    exact ⟨N,fun u => hN u (by intro j hj; omega)⟩
  let Bad := fun n => {u : Address // ¬ Covered c r n u}
  have child (n : Nat) (u : Bad n) : ∃ v : Bad (n+1), Agree n v.val u.val := by
    by_cases e : Covered c r (n+1) (put u.val n false)
    · exact ⟨⟨put u.val n true,fun t => u.property (covered_join c r n _ e t)⟩,
          put_low _ _ _⟩
    · exact ⟨⟨put u.val n false,e⟩,put_low _ _ _⟩
  let f : ∀ n, Bad n := Nat.rec (motive := Bad) ⟨root,ok⟩
    (fun n u => Classical.choose (child n u))
  have link (n : Nat) : Agree n (f (n+1)).val (f n).val :=
    Classical.choose_spec (child n (f n))
  let u := fun j => (f (j+1)).val j
  have pref (n : Nat) : Agree n u (f n).val := by
    intro j hj
    change j+1 ≤ n at hj
    induction hj with
    | refl => rfl
    | @step i hi ih => exact ih.trans (link i j hi).symm
  obtain ⟨i,hi⟩ := h u
  apply False.elim
  apply (f (r i)).property
  refine ⟨i+1, ?_⟩
  intro v hv
  exact ⟨i,Nat.lt_succ_self _,fun j hj =>
    (hv j hj).trans (((pref _ j hj).symm).trans (hi j hj))⟩

/-- Finite sum over the first N terms. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumTo f n + f n

private theorem sum_ge {N i : Nat} (f : Nat → Nat) (h : i < N) : f i ≤ sumTo f N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [sumTo]
    by_cases e : i = N
    · rw [e]; omega
    · have := ih (by omega)
      omega

open Classical in
private noncomputable def piece (D n r : Nat) (u v : Address) :=
  if Agree (min n r) u v then 2^(D-max n r) else 0

private theorem part (D n r : Nat) (u v : Address) (h : n < D) :
    piece D n r u v =
      piece D (n+1) r (put u n false) v + piece D (n+1) r (put u n true) v := by
  by_cases hn : r ≤ n
  · have eq : 2^(D-n) = 2^(D-(n+1)) + 2^(D-(n+1)) := by
      rw [show D-n = D-(n+1)+1 by omega, Nat.pow_succ,Nat.mul_two]
    unfold piece
    simp only [Nat.max_eq_left hn,Nat.max_eq_left (by omega : r ≤ n+1),eq]
    split <;> split <;> split <;>
      simp only [show min n r = r by omega, show min (n+1) r = r by omega,
        put_old u v n r false hn,put_old u v n r true hn] at * <;>
        first | contradiction | rfl
  · unfold piece
    simp only [Nat.max_eq_right (by omega : n ≤ r),Nat.max_eq_right (by omega : n+1 ≤ r)]
    cases e : v n <;> split <;> split <;> split <;>
      simp [show min n r = n by omega, show min (n+1) r = n+1 by omega,put_new,e] at * <;>
        contradiction

private noncomputable def cost (N D n : Nat) (u : Address) :=
  sumTo (fun i => piece D n (r i) u (c i)) N

private theorem cost_split (N D n : Nat) (u : Address) (h : n < D) :
    cost c r N D n u =
      cost c r N D (n+1) (put u n false) + cost c r N D (n+1) (put u n true) := by
  unfold cost
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [sumTo,sumTo,sumTo,part D n (r N) u (c N) h]
    omega

private theorem kraft_finite {N D : Nat}
    (h : ∀ u, ∃ i, i < N ∧ Agree (r i) u (c i))
    (le : ∀ i, i < N → r i ≤ D) :
    2^D ≤ sumTo (fun i => 2^(D-r i)) N := by
  have lower (j : Nat) : ∀ n u, n+j=D → 2^j ≤ cost c r N D n u := by
    induction j with
    | zero =>
      intro n u e
      rw [show n=D by omega]
      obtain ⟨i,hi,t⟩ := h u
      unfold cost
      apply Nat.le_trans _ (sum_ge _ hi)
      simp [piece,Nat.min_eq_right (le i hi),Nat.max_eq_left (le i hi),t]
    | succ j ih =>
      intro n u e
      rw [cost_split c r _ _ _ _ (by omega),Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih _ _ (by omega)) (ih _ _ (by omega))
  have z (x y : Address) : Agree 0 x y := by intro j hj; omega
  simpa [cost,piece,z] using lower D 0 (fun _ => false) (by omega)

theorem kraft (h : ∀ u : Address, ∃ i, ∀ j, j < r i → u j = c i j) :
    ∃ N D : Nat, (∀ i, i < N → r i ≤ D) ∧ 2^D ≤ sumTo (fun i => 2^(D-r i)) N := by
  obtain ⟨N,hN⟩ := finite_cover c r h
  have bounded (k : Nat) : ∃ D, ∀ i, i < k → r i ≤ D := by
    induction k with
    | zero => exact ⟨0,by intro i hi; omega⟩
    | succ k ih =>
      obtain ⟨D,hD⟩ := ih
      refine ⟨max D (r k), ?_⟩
      intro i hi
      by_cases e : i=k
      · rw [e]; omega
      · have := hD i (by omega)
        omega
  obtain ⟨D,hD⟩ := bounded N
  exact ⟨N,D,hD,kraft_finite c r hN hD⟩

/-- If addresses first differing at i map to inputs first differing at l+k*i,
then any cover whose ith piece fixes r i of these positions has total cost
at least one in weights 2^(-r i). This is expressed at a common finite depth D. -/
theorem code_cover {M : Nat} (h : BinaryCode M) :
    ∃ l k : Nat, 0 < k ∧ ∀ (U : Nat → Stream → Prop) (r : Nat → Nat),
      (∀ u, Admitted M u → ∃ i, U i u) →
      (∀ i u v, U i u → U i v → ∀ j, j < r i → u (l+k*j) = v (l+k*j)) →
      ∃ N D : Nat, (∀ i, i < N → r i ≤ D) ∧
        2^D ≤ sumTo (fun i => 2^(D-r i)) N := by
  obtain ⟨l,k,F,hk,ok,dist⟩ := h
  refine ⟨l,k,hk,?_⟩
  intro U r cover narrow
  have choose (i : Nat) : ∃ t : Address, ∀ b, U i (F b) → Agree (r i) b t := by
    by_cases nonempty : ∃ a : Address, U i (F a)
    · obtain ⟨a,ha⟩ := nonempty
      refine ⟨a,?_⟩
      intro b hb j hj
      induction j using Nat.strongRecOn with
      | ind j ih =>
        apply Classical.byContradiction
        intro ne
        exact (dist b a j (fun t ht => ih t ht (by omega)) ne).2
          (narrow i _ _ hb ha j hj)
    · exact ⟨fun _ => false,fun a ha => False.elim (nonempty ⟨a,ha⟩)⟩
  apply kraft (fun i => Classical.choose (choose i)) r
  intro b
  obtain ⟨i,hi⟩ := cover _ (ok b)
  exact ⟨i, Classical.choose_spec (choose i) b hi⟩

end Cantor.Walk
