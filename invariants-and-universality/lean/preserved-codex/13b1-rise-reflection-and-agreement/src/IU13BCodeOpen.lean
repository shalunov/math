import IU13BCodeCylinder

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem covers_opens (s : SigmaOn M (M.power M.omega) B)
    (code : ∀ U, M.mem U B ↔ Good M M.omega (M.power M.omega) U)
    (v : CantorOpen M V) : M.mem V B := by
  obtain ⟨D,d,h⟩ := short_reals M
  obtain ⟨J,j⟩ := M.cartesian M.omega D
  obtain ⟨R,r⟩ := M.relate J B (push V (M.env (M.power M.omega)))
    (fun t => M.sub (t 1) (t 2) ∧ ∃ i a, t 0 = M.ordered i a ∧ ∀ y,
      M.mem y (t 1) ↔ M.mem y (t 3) ∧ same M i a y) (by unfold same; int16410)
  change M.Rel J B R (fun z U => M.sub U V ∧ ∃ i a, z = M.ordered i a ∧
    ∀ y, M.mem y U ↔ real M y ∧ same M i a y) at r
  obtain ⟨K,c,e⟩ := small_image r (count_product j (M.refl_bound _) d) (by
    rintro _ _ _ _ _ _ ⟨_,i,a,rfl,m⟩ ⟨_,_,_,k,n⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
    exact M.laws.ext _ _ fun y => (m _).trans (n _).symm)
  obtain ⟨A,k,u⟩ := Line.Dyad.count_union s c (fun _ m => ((e _).mp m).1)
  suffices eq : V = A from eq.symm ▸ k
  apply M.laws.ext
  intro x
  rw [u]
  constructor
  · intro hx
    obtain ⟨i,hi,w⟩ := v.2 _ hx
    obtain ⟨a,_,t⟩ := Wadge.truncate hi x
    have ma := (h _).mpr ⟨i,hi,fun _ n => ((t _).mp n).1⟩
    have f : same M i a x := fun _ n => (t _).trans ⟨And.right,fun y => ⟨n,y⟩⟩
    obtain ⟨U,m,b⟩ := basic s code a hi
    refine ⟨U,(e _).mpr ⟨m,_,(j _).mpr ⟨i,a,hi,ma,rfl⟩,?_,i,a,rfl,b⟩,
      (b _).mpr ⟨v.1 _ hx,f⟩⟩
    intro y my
    obtain ⟨hy,q⟩ := (b _).mp my
    exact w _ hy fun _ n => (f _ n).symm.trans (q _ n)
  rintro ⟨U,i,l⟩
  obtain ⟨_,_,_,p,_⟩ := (e _).mp i
  exact p _ l

theorem characterization (top : ∀ U, M.mem U T ↔ CantorOpen M U)
    (s : Generated M (M.power M.omega) T B) (U : M.obj) :
    M.mem U B ↔ Good M M.omega (M.power M.omega) U := by
  obtain ⟨D,d,k⟩ := algebra (M.power M.omega)
  constructor
  · exact fun i => (k _).mp (s.least D d (fun _ h => covers_opens d k ((top _).mp h)) _ i)
  rintro ⟨_,⟨t,c,_⟩,_,m,_,p⟩
  exact borel top s t c m p

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
