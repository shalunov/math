import RowEnergy1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}
variable {N₀ : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {e outer Z i test : S.{u}}
open IU1795.Ordinary.Images
variable {g d : Weight.Raw.{u}} {j : ℕ}
  {D₁ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}

def Discrepancy {R : Type} [AddCommGroup R] [One R] (norm : AddGroupNorm R) (p : ℝ)
    (V : S.{u}) (N : Clock O) (Θ Rl S₀ F₀ T W₀ ν : S.{u})
    (g : Weight.Raw.{u}) (j k : ℕ) :=
  ∃ x ∈ S₀, ∃ y ∈ Rl, pairSet x y ∈ T ∧ ∃ l, RowFaces V N k Θ F₀ x l ∧
    ∃ w ∈ O, ∃ z ∈ g.X, block g W₀ w (fun i => pairSet (N.tick k) (l i)) (digits k) z ∧
      ∃ t, pairSet z t ∈ ν ∧ ∃ b : ℕ, (b = j ∨ b = 0) ∧
        ¬(rad N 1 b ∈ t ↔ rowLength norm p V (N.tick k) Θ S₀ F₀ T w l < 1 / 2^b)

/-- At the chosen arity at least one cut of an embedded guest's
actual sum disagrees with the finite packing energy of its row. -/
theorem discrepancy {R : Type} [AddCommGroup R] [One R] (norm : AddGroupNorm R)
    (unit : norm 1 = 1) {p : ℝ} (hp : 2 < p) (c : Frame V m)
    (C : Coding V O K Rl) (down : ∀ n ∈ O, Normalize.sub n O)
    (hk : 2 ≤ k) (small : (k : ℝ) ^ (1/p - 1/2) < 1 / 2^j)
    (sl : Slice V (N.tick k) Θ S₀ F₀) (fn : SetFunction S₀ Rl T)
    (bad : WrongCut V N Θ Rl S₀ F₀ T W₀ ν g j k) :
    Discrepancy norm p V N Θ Rl S₀ F₀ T W₀ ν g j k := by
  obtain ⟨x,hx,y,hy,e,l,r,w,hw,z,hz,b,t,v,u⟩ := bad
  have eq := rowLength_eq (w := w) norm unit hp c C.omega down (by omega) sl hx r fn
    (c.down C.reals hy) e
  refine ⟨x,hx,y,hy,e,l,r,w,hw,z,hz,b,t,v,?_⟩
  rcases u with ⟨mark,out⟩|⟨unmark,inside⟩
  · exact ⟨j,.inl rfl,fun h => out (h.mpr ((eq.1 mark).symm ▸ small))⟩
  refine ⟨0,.inr rfl,fun h => ?_⟩
  have x := h.mp inside
  rw [eq.2 unmark,pow_zero,div_one] at x
  exact (lt_irrefl _ x)

theorem afterTest {R : Type} [AddCommGroup R] [One R] (norm₀ : AddGroupNorm R)
    (unit : norm₀ 1 = 1) (p : ℝ) (hp : 2 < p) (c : Frame V m)
    (mi : Minimum M V κ θ) (ht : segment M θ ∈ V)
    (banked : TableBank H code N₀ (segment M θ) J A₀ Z₀ R₀ bank)
    (idx : Cells D₁ A₀ W) (hj : J ∈ V) (hh : h ∈ J)
    (norm : Normalized code J L Y H)
    (entry : Normalize.Entry V (segment M κ) L Y h (d.indexed (segment M κ) β))
    (tests : H.testGraph code J test) (s : AdditiveGuest V g) (q : Hom V g d E)
    (wt : Gauge V g δ Z ν) (win : Window code H N₀ d h test E ν Z i b j)
    (basis : Assignment V W W₀ g) :
    ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ^ (1/p - 1/2) < 1 / 2^j ∧
      ∃ T, pairSet (N₀.tick k) T ∈ bank ∧ ∃ s f, Slice V (N₀.tick k) (segment M θ) s f ∧
        Discrepancy norm₀ p V N₀ (segment M θ) Rl s f T W₀ ν g j k := by
  obtain ⟨m,hm⟩ := IU179.smallRow (ε := 1 / 2^j) hp (by positivity)
  let k := m + 2
  have hk : 2 ≤ k := Nat.le_add_left _ _
  have h := (banked.candidates.arities _).mpr ⟨N₀.mem k,(N₀.lt _ _).mpr hk⟩
  obtain ⟨T,_,edge⟩ := (banked.fn.2 _ h).1
  obtain ⟨s₀,f₀,sl,_⟩ := slices c D₁ code.omega (ordinalDown mi.omega) (N₀.mem k)
  have miss := banked.missed _ _ edge _ _ sl
  have bad := wrongCut c mi ht hk h sl miss idx hj hh norm entry tests s q wt win basis
  exact ⟨k,hk,hm,T,edge,s₀,f₀,sl,discrepancy norm₀ unit hp c code (ordinalDown mi.omega)
    hk hm sl miss.1 bad⟩

end IU1795.Ordinary.Transport
end
