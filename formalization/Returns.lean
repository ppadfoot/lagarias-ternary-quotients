import Digits
namespace Cantor.Returns

def Block (l r x : Nat) : Prop := 3^l = r ∧ Word l x

theorem join {l r x k s y : Nat} (a : Block l r x) (b : Block k s y) :
    Block (l+k) (r*s) (x+r*y) := by
  obtain ⟨rfl,ha⟩ := a
  obtain ⟨rfl,hb⟩ := b
  exact ⟨Nat.pow_add .., word_append ha hb⟩

theorem digits (j : Nat) :
    ∃ r u : Nat, r = 1+20*u ∧ Block (4*j) r u ∧ Block (4*j) r (3*u) := by
  induction j with
  | zero => exact ⟨1,0,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | succ j ih =>
    obtain ⟨r,u,hu,ha,hb⟩ := ih
    refine ⟨81*r,4+81*u, by omega, ?_, ?_⟩
    · rw [show 4*(j+1) = 4+4*j by omega]
      exact join (show Block 4 81 4 from ⟨rfl, by simp [Word]⟩) ha
    · rw [show 4*(j+1) = 4+4*j by omega, show 3*(4+81*u) = 12+81*(3*u) by omega]
      exact join (show Block 4 81 12 from ⟨rfl, by simp [Word]⟩) hb

theorem pad {k x n r : Nat} (h : Word k x) (q : 3^n = r) :
    Block (n+k) (r*3^k) x := by
  obtain ⟨hl,hw⟩ := join (show Block k (3^k) x from ⟨rfl,h⟩)
       (show Block n r 0 from ⟨q,word_zero _⟩)
  rw [Nat.add_comm, Nat.mul_comm]
  exact ⟨hl, by simpa using hw⟩

def Path (M c d l x : Nat) : Prop :=
  Word l x ∧ ∃ y : Nat, Word l y ∧ M*x+c = y+3^l*d

private theorem path {M c d l l₀ l₁ r s x y : Nat}
    (a : Block l₀ r x) (b : Block l₁ s y)
    (hl : l₀ = l) (hl' : l₁ = l) (he : M*x+c = y+r*d) : Path M c d l x := by
  subst l₀; subst l₁
  exact ⟨a.2,y,b.2,by rw [a.1]; exact he⟩

theorem entry23 {D r u : Nat} (hu : r = 1+20*u)
    (a : Block D r u) (b : Block D r (3*u)) :
    ∃ x, Path (621*(81*r)-20) 0 23 (3*D+18) x := by
  have P := join (show Block 4 81 4 from ⟨rfl, by simp [Word]⟩)
    (join a (join (pad (show Word 7 13 by simp [Word]) a.1)
                   (pad (show Word 7 1 by simp [Word]) a.1)))
  have Q := join (pad (show Word 4 1 by simp [Word]) a.1)
    (join (show Block 7 2187 36 from ⟨rfl, by simp [Word]⟩)
          (join b (pad (show Word 7 280 by simp [Word]) a.1)))
  refine ⟨_, path P Q (by omega) (by omega) ?_⟩
  rw [Nat.add_zero, show 621*(81*r)-20 = 50281+1006020*u by omega, hu]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  simp only [← Nat.mul_assoc]
  omega

set_option maxHeartbeats 1500000 in
theorem longReturn {D r u : Nat} (hu : r = 1+20*u)
    (a : Block D r u) (b : Block D r (3*u)) :
    ∃ x, x%3=1 ∧ Path (621*(81*r)-20) (69*(81*r)) (69*(81*r)) (3*D+18) x := by
  have B := join a (join (show Block 8 6561 1003 from ⟨rfl, by simp [Word]⟩)
         (join b (join (pad (show Word 8 3 by simp [Word]) a.1)
                       (show Block 2 9 1 from ⟨rfl, by simp [Word]⟩))))
  have Z := join (pad (show Word 3 1 by simp [Word]) a.1)
    (join (show Block 5 243 112 from ⟨rfl,by simp [Word]⟩)
      (join a (join (show Block 8 6561 1066 from ⟨rfl, by simp [Word]⟩)
         (join b (show Block 2 9 4 from ⟨rfl, by simp [Word]⟩)))))
  refine ⟨_, ?_, path B Z (by omega) (by omega) ?_⟩
  · rw [Nat.mul_add, Nat.mul_comm r 1003, ← Nat.mul_assoc, Nat.mul_comm r 6561,
        show 6561*r = 3*(2187*r) by omega, Nat.mul_assoc 3]
    omega
  · rw [show 621*(81*r)-20 = 50281+1006020*u by omega, hu]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    simp only [← Nat.mul_assoc]
    omega

theorem shortReturn (k : Nat) :
    ∃ x, x%3=0 ∧ Path (621*81^k-20) (69*81^k) (69*81^k) (4*k+3) x := by
  have he : 3^(4*k) = 81^k := Nat.pow_mul _ _ _
  have hx := join (show Block (4*k) (81^k) 0 from ⟨he,word_zero _⟩)
                  (show Block 3 27 3 from ⟨rfl, by simp [Word]⟩)
  have hy := join (show Block (4*k) (81^k) 0 from ⟨he,word_zero _⟩)
                  (show Block 3 27 9 from ⟨rfl, by simp [Word]⟩)
  refine ⟨_, ?_, path hx hy rfl rfl ?_⟩
  · omega
  · have hh : 0 < 81^k := Nat.pow_pos (by decide)
    generalize 81^k = t at hh ⊢
    have hm : 621*t-20 + 20 = 621*t := by omega
    have hu := congrArg (· * (t*3)) hm
    simp only [Nat.zero_add, Nat.add_mul, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at hu ⊢
    simp only [← Nat.mul_assoc] at hu ⊢
    rw [Nat.mul_add] at hu
    omega

theorem Path.concat {M c d e l k x y : Nat} (a : Path M c d l x)
    (b : Path M d e k y) : Path M c e (l+k) (x+3^l*y) := by
  obtain ⟨hx,u,hu,h⟩ := a
  obtain ⟨hy,v,hv,h'⟩ := b
  refine ⟨word_append hx hy, u+3^l*v, word_append hu hv, ?_⟩
  rw [Nat.mul_add, Nat.add_right_comm, h, Nat.mul_left_comm M (3^l), Nat.add_assoc,
      ← Nat.mul_add, Nat.add_comm d, h', Nat.mul_add, Nat.pow_add, Nat.mul_assoc,
      Nat.add_assoc]

/-- Initial prefix, followed by two loops distinguished by their first digit. -/
def Returns (M c p a b : Nat) : Prop :=
  (∃ x, Path M 0 c p x) ∧ (∃ x, x%3=0 ∧ Path M c c a x) ∧
  (∃ x, x%3=1 ∧ Path M c c b x)

theorem returns (k : Nat) :
    Returns (621*81^k-20) (69*81^k)
      (if k=0 then 10 else 12*k+8) (4*k+3) (if k=0 then 12 else 12*k+6) := by
  refine ⟨?_,shortReturn k,?_⟩
  · cases k with
    | zero =>
      exact ⟨6817, by simp [Word], 22636, by simp [Word], by decide⟩
    | succ j =>
      obtain ⟨r,u,hu,a,b⟩ := digits j
      have hr : r = 81^j := a.1.symm.trans (Nat.pow_mul 3 4 j)
      obtain ⟨x,hx⟩ := entry23 hu a b
      have next : Path (621*(81*r)-20) 23 (69*(81*r)) 2 1 := by
        exact ⟨by simp [Word],3,by simp [Word],by omega⟩
      rw [if_neg (Nat.succ_ne_zero _), Nat.pow_succ', ← hr,
          show 12*(j+1)+8 = 3*(4*j)+18+2 by omega]
      exact ⟨_, hx.concat next⟩
  · cases k with
    | zero =>
      exact ⟨61354, by decide, by simp [Word],204394,by simp [Word],by decide⟩
    | succ j =>
      obtain ⟨r,u,hu,a,b⟩ := digits j
      have hr : r = 81^j := a.1.symm.trans (Nat.pow_mul 3 4 j)
      rw [if_neg (Nat.succ_ne_zero _), Nat.pow_succ', ← hr,
          show 12*(j+1)+6 = 3*(4*j)+18 by omega]
      exact longReturn hu a b

end Cantor.Returns
