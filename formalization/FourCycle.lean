import ZeroCut

/-! A common four-cycle after the scale of the multiplier is taken out. -/
namespace Cantor.Delay
open Walk

theorem reverse_formula {M Q : ℕ} {y : ℝ} (hm : M%20=1)
    (e : (M:ℝ)*(81/20) = (Q:ℝ)*y) (i : ℕ) :
    headCarry M Q (81/20) y i = (M/20)*(3^i%20) := by
  let D := M/20
  let N : ℕ := 3^(i+4)
  have he : M = 20*D+1 := by unfold D; omega
  have he' : (M:ℝ) = 20*(D:ℝ)+1 := by exact_mod_cast he
  have base : (3:ℝ)^i*(81/20) = (N:ℝ)/(20:ℕ) := by
    dsimp [N]
    push_cast
    rw [pow_add]
    ring
  have extra : (3:ℝ)^i*((Q:ℝ)*y) = (N:ℝ)/(20:ℕ) + ((N*D:ℕ):ℝ) := by
    rw [← e,he']
    dsimp [N]
    push_cast
    rw [pow_add]
    ring
  have mod : N%20 = 3^i%20 := by
    unfold N
    rw [pow_add, Nat.mul_mod, show 3^4%20=1 by decide, mul_one, Nat.mod_mod]
  unfold headCarry trunc3
  rw [extra,base,Nat.floor_add_natCast (by positivity),Nat.floor_div_natCast,Nat.floor_natCast]
  change N/20 + N*D - M*(N/20) = D*(3^i%20)
  rw [← mod,he]
  have z : N*D = D*(N%20) + D*20*(N/20) := by
    calc
      _ = (N%20+20*(N/20))*D := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [z,add_mul,one_mul,mul_comm 20 D]
  omega

theorem family_reverse_cycle (k i : ℕ) :
    let M := 621*81^k - 20
    let Q := 27*81^k
    let z := (M/20)*(3^i%20)
    headCarry M Q (81/20) (93 + 3/20 - 3/(81:ℝ)^k) i = z ∧ ¬Path (Carry M) 0 z := by
  have eq := family_three_tests k
  have pair := (eq.1 _ _).mpr ⟨rfl,rfl⟩
  have m : (621*81^k-20)%20=1 := by
    have r : 81^k%20=1 := by rw [Nat.pow_mod,show 81%20=1 by decide,one_pow]; rfl
    have h : 0 < 81^k := by positivity
    omega
  have u := reverse_formula m pair.2.2.2.2 i
  exact ⟨u,u ▸ eq.2.1 _ _ pair i⟩

end Cantor.Delay
