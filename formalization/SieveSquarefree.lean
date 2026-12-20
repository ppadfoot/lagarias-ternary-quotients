import Sieve13
import Mathlib.Algebra.Squarefree.Basic

open Filter Topology
namespace Cantor

theorem Sieve.remove_squares {T g : ℕ} (hT : 3 ≤ T) (hg : g%24 = 13)
    (rough : Sieve.Rough T g) :
    ∃ d : ℕ, d%24 = 13 ∧ d ∣ g ∧ Sieve.Rough T d ∧ Squarefree d := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    by_cases ok : Squarefree g
    · exact ⟨g,hg,dvd_refl g,rough,ok⟩
    change ¬ ∀ a : ℕ, a*a ∣ g → IsUnit a at ok
    obtain ⟨a,ha⟩ := Classical.not_forall.mp ok
    obtain ⟨sq,non⟩ := Classical.not_imp.mp ha
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 from
      fun e => non (e.symm ▸ isUnit_one))
    have div : p*p ∣ g := (mul_dvd_mul hpa hpa).trans sq
    have big := rough p ((dvd_mul_right p p).trans div) hp.one_lt
    have eq := (Sieve.square_one hp (hT.trans_lt big)).mul_right (g/(p*p))
    rw [Nat.mul_div_cancel' div,one_mul] at eq
    have sub := Nat.div_dvd_of_dvd div
    have step := Nat.div_lt_self (by omega : 0 < g) (show 1 < p*p from
      hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))
    obtain ⟨d,r,f,u,v⟩ := ih _ step (Eq.trans eq.symm hg) (fun a h => rough a (h.trans sub))
    exact ⟨d,r,f.trans sub,u,v⟩

/-- The version of the sieve with squarefree witness. -/
theorem sieve13_squarefree (T : ℕ) (hT : 3 ≤ T) :
    Tendsto (fun n : ℕ => (count (fun q => ¬ ∃ g : ℕ, g%24 = 13 ∧ g ∣ q ∧
      (∀ a, a ∣ g → 1 < a → T < a) ∧ Squarefree g) n : ℝ) / n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (sieve13 T hT)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply count_le
  rintro q bad ⟨g,hg,hq,rough⟩
  obtain ⟨d,r,f,u,v⟩ := Sieve.remove_squares hT hg rough
  exact bad ⟨d,r,f.trans hq,u,v⟩

end Cantor
