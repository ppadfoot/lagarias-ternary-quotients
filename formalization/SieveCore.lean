import Counting
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology
open scoped BigOperators
namespace Cantor.Sieve
noncomputable section
open Classical

/-! Finite residue sieve for rough divisors. No prime distribution estimates. -/

def Rough (T n : ℕ) : Prop := ∀ a, a ∣ n → 1 < a → T < a
def Missing (T q : ℕ) : Prop := ¬ ∃ g : ℕ, g % 24 = 13 ∧ g ∣ q ∧ Rough T g
def Forbidden (T : ℕ) (K : Finset ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ T < p ∧ p % 24 ∉ K
def Avoid (T : ℕ) (K : Finset ℕ) (q : ℕ) : Prop :=
  ∀ p : ℕ, Forbidden T K p → ¬ p ∣ q
def Blocks (T : ℕ) (K : Finset ℕ) : Prop :=
  ∀ b : ℕ, b % 24 = 13 → Rough T b → ∃ p : ℕ, Forbidden T K p ∧ p ∣ b

variable {T q b p d n P : ℕ} {K : Finset ℕ}

theorem rough_iff : Rough T b ↔ ∀ p : ℕ, p.Prime → p ∣ b → T < p := by
  constructor
  · intro h p hp hd
    exact h p hd hp.one_lt
  · intro h a hd ha
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    exact (h p hp (hpa.trans hd)).trans_le (Nat.le_of_dvd (by omega) hpa)

theorem rough_mul (h1 : Rough T p) (h2 : Rough T d) : Rough T (p*d) := by
  rw [rough_iff] at *
  intro r hr hrpd
  rcases hr.dvd_mul.mp hrpd with h|h
  · exact h1 r hr h
  · exact h2 r hr h

theorem rough_prime (hp : p.Prime) (ht : T < p) : Rough T p := by
  intro a hd ha
  rwa [(Nat.dvd_prime_two_le hp ha).mp hd]

theorem square_one (hp : p.Prime) (h : 3 < p) : p*p ≡ 1 [MOD 24] := by
  have h2 := hp.eq_two_or_odd
  have h3 : ¬ 3 ∣ p := fun d => by
    have := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp d
    omega
  have hr : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  rw [Nat.ModEq,Nat.mul_mod]
  rcases hr with a|a|a|a|a|a|a|a <;> rw [a]

/-- Multiply or cancel a prime already used. Either operation has the same
effect on the residue modulo 24. -/
theorem toggle (hT : 3 ≤ T) (hp : p.Prime) (ht : T < p) (hpq : p ∣ q)
    (hd : Rough T d) (hdq : d ∣ q) :
    ∃ e, Rough T e ∧ e ∣ q ∧ e ≡ p*d [MOD 24] := by
  by_cases h : p ∣ d
  · have sub := Nat.div_dvd_of_dvd h
    refine ⟨d/p,fun a ha => hd a (ha.trans sub),sub.trans hdq,?_⟩
    have step := (square_one hp (hT.trans_lt ht)).mul_right (d/p)
    rw [mul_assoc, Nat.mul_div_cancel' h, one_mul] at step
    exact step.symm
  · exact ⟨p*d,rough_mul (rough_prime hp ht) hd,
      (hp.coprime_iff_not_dvd.mpr h).mul_dvd_of_dvd_of_dvd hpq hdq,Nat.ModEq.refl _⟩

theorem represent (hT : 3 ≤ T) (hb : 0 < b)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → ∃ r : ℕ, r.Prime ∧ T < r ∧ r ∣ q ∧ r ≡ p [MOD 24]) :
    ∃ d : ℕ, Rough T d ∧ d ∣ q ∧ d ≡ b [MOD 24] := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h1 : b = 1
    · subst b
      exact ⟨1,by intro a ha; have := Nat.le_of_dvd Nat.one_pos ha; omega,one_dvd _,Nat.ModEq.refl _⟩
    obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨r,hr,ht,hrq,e⟩ := h p hp hpb
    obtain ⟨d,hd,hdq,x⟩ := ih (b/p) (Nat.div_lt_self hb hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hb hpb) hp.pos)
      (fun p' hp' h' => h p' hp' (h'.trans (Nat.div_dvd_of_dvd hpb)))
    obtain ⟨g,hg,hgq,y⟩ := toggle hT hr ht hrq hd hdq
    have z := y.trans (e.mul x)
    rw [Nat.mul_div_cancel' hpb] at z
    exact ⟨g,hg,hgq,z⟩

def types (T : ℕ) : Finset (Finset ℕ) := ((range 24).powerset).filter (Blocks T)

/-- Every failure avoids all primes in one of finitely many sets. -/
theorem classify (hT : 3 ≤ T) (bad : Missing T q) :
    ∃ K ∈ types T, Avoid T K q := by
  let K := (range 24).filter (fun j => ∃ r : ℕ, r.Prime ∧ T < r ∧ r ∣ q ∧ r % 24 = j)
  refine ⟨K,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩,?_⟩
  · intro b hb hrough
    by_contra no
    have rep (p : ℕ) (hp : p.Prime) (hpb : p ∣ b) :
        ∃ r : ℕ, r.Prime ∧ T < r ∧ r ∣ q ∧ r ≡ p [MOD 24] := by
      have hm : p % 24 ∈ K := by
        by_contra out
        exact no ⟨p,⟨hp,hrough p hpb hp.one_lt,out⟩,hpb⟩
      exact (mem_filter.mp hm).2
    obtain ⟨d,hd,hdq,e⟩ := represent hT (by omega : 0 < b) rep
    exact bad ⟨d,Eq.trans e hb,hdq,hd⟩
  · rintro p ⟨hp,ht,out⟩ hpq
    exact out (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p (by decide)),p,hp,ht,hpq,rfl⟩)

/-- L fixes the small primes and the target residue. -/
def base (T : ℕ) := 24*T.factorial
def initial (T : ℕ) := 12 * (∏ i ∈ range (T+1), (2*i+1)) + 1

theorem base_pos (T : ℕ) : 0 < base T := Nat.mul_pos (by decide) (Nat.factorial_pos T)

theorem progression (e : b ≡ initial T [MOD base T]) :
    b % 24 = 13 ∧ Rough T b := by
  have e24 := e.of_dvd (dvd_mul_right 24 T.factorial)
  have oddprod (s : Finset ℕ) : (∏ i ∈ s, (2*i+1)) % 2 = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha, Nat.mul_mod, ih, show (2*a+1)%2 = 1 by omega]
  have target : b % 24 = 13 := by
    unfold initial Nat.ModEq at e24
    have := oddprod (range (T+1))
    omega
  refine ⟨target,rough_iff.mpr ?_⟩
  intro p hp hpb
  by_contra! h
  have odd : p%2 = 1 := by
    rcases hp.eq_two_or_odd with rfl|a
    · omega
    · exact a
  have fac : p ∣ base T := dvd_mul_of_dvd_right (hp.dvd_factorial.mpr h) _
  have bad := (e.dvd_iff fac).mp hpb
  have aux := dvd_prod_of_mem (fun i : ℕ => 2*i+1) (show p/2 ∈ range (T+1) by
    rw [mem_range]; omega)
  dsimp only at aux
  rw [show 2*(p/2)+1 = p by omega] at aux
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right aux 12)).mp bad)

theorem new_coprime (hT : 3 ≤ T) (hp : p.Prime) (gt : T < p) :
    p.Coprime (base T) := by
  rw [hp.coprime_iff_not_dvd,base]
  intro d
  rcases hp.dvd_mul.mp d with h|h
  · rw [show 24 = 3 * 2^3 by decide] at h
    rcases hp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
  · exact (Nat.not_le_of_lt gt) (hp.dvd_factorial.mp h)

end
end Cantor.Sieve
