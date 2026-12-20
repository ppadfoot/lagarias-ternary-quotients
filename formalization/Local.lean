import Classification

/-! Explicit local digit polynomials when the larger exponent is at
least twice the smaller one. The correction -(3-t)W vanishes at 3. -/
namespace CantorTwo

private def patched (n k : Nat) (Q W : Seq) : Seq :=
  fun i => output n k Q i - 3*W i + shift 1 W i

private def separatedQ (n k : Nat) : Seq :=
  fun i => if i < k ∨ i=n-1 ∨ i=n+k-1 then 1 else 0

private def separatedW (n k : Nat) : Seq := mono (n+k-1)

private def boundaryQ (k : Nat) : Seq :=
  fun i => if i ≤ k ∨ i=2*k ∨ i=3*k ∨ i=4*k-1 then 1 else 0

private def boundaryW (k : Nat) : Seq :=
  fun i => if i=2*k ∨ i=3*k then 1 else 0

set_option maxHeartbeats 1500000 in
private theorem sep_binary {n k : Nat} (hk : 2 ≤ k) (hn : 2*k < n) :
    Binary (patched n k (separatedQ n k) (separatedW n k)) := by
  intro i
  simp only [Bit,patched,output,shift,separatedQ,separatedW,mono]
  repeat' first | omega | split

set_option maxHeartbeats 1500000 in
private theorem boundary_binary {k : Nat} (hk : 2 ≤ k) :
    Binary (patched (2*k) k (boundaryQ k) (boundaryW k)) := by
  intro i
  simp only [Bit,patched,output,shift,boundaryQ,boundaryW]
  repeat' first | omega | split



/-- The nonzero correction at a single position is enough to exclude
all polynomial quotients, by the forcing theorem. -/
theorem local_pair {n k : Nat} (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    ∃ P Q W : Seq, Binary P ∧ Binary Q ∧ Q 0 = 1 ∧ FiniteSeq Q ∧ FiniteSeq W ∧
      P ≠ output n k Q ∧ P = (fun i => output n k Q i - 3 * W i + shift 1 W i) := by
  by_cases h : n = 2*k
  · subst n
    refine ⟨_, boundaryQ k, boundaryW k, boundary_binary hk, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro i
      unfold Bit boundaryQ
      split <;> omega
    · simp [boundaryQ]
    · exact ⟨4*k, fun i e => by unfold boundaryQ; split <;> omega⟩
    · exact ⟨4*k, fun i e => by unfold boundaryW; split <;> omega⟩
    · intro e
      have c := congrFun e (2*k)
      simp [patched, shift,boundaryW,show 1 ≤ 2*k by omega,
        show 2*k-1 ≠ 2*k by omega, show 2*k-1 ≠ 3*k by omega] at c
      omega
  · refine ⟨_, separatedQ n k, separatedW n k, sep_binary hk (by omega : 2*k < n),
        ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro i
      unfold Bit separatedQ
      split <;> omega
    · simp [separatedQ,show 0<k by omega]
    · exact ⟨n+k, fun i e => by unfold separatedQ; split <;> omega⟩
    · exact ⟨n+k, fun i e => by unfold separatedW mono; split <;> omega⟩
    · intro e
      have c := congrFun e (n+k-1)
      simp [patched,shift,separatedW,mono,show 1 ≤ n+k-1 by omega,
        show n+k-1-1 ≠ n+k-1 by omega] at c
      omega

end CantorTwo
