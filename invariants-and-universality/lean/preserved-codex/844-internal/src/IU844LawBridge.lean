import IU844Sums
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000

namespace Bridge
variable (Lk : Bridge z w)
include Lk

theorem law {P : M → Prop} (sig : SigmaAlgebra w X D) (dom : ∀ x, x ∈ᵐ D ↔ P x) :
    FiniteLaw w X D m ↔ IU842.law z w P m := by
  have empty : z ∈ᵐ D := by
    obtain ⟨u,d,hu⟩ := sig.2.2.1 X sig.1
    have e : EmptySet u := fun x h => let a := (d x).1 h; a.2 a.1
    exact Lk.zf.emptyUnique e Lk.ez ▸ hu
  constructor
  · rintro ⟨_,gm,ty,em,sm,co⟩
    have fm : IU842.fn m P (IU842.cut z w) := by
      refine ⟨?_,fun x px => gm.2 _ ((dom x).2 px)⟩
      intro u um
      obtain ⟨x,y,xd,o⟩ := gm.1 u um
      exact ⟨x,y,(dom x).1 xd,Lk.real.mp (ty x y xd ⟨u,um,o⟩),o⟩
    refine ⟨fm,?_,?_,?_⟩
    · obtain ⟨x,zx⟩ := gm.total empty
      exact Lk.zf.emptyUnique (em _ _ Lk.ez zx) Lk.ez ▸ zx
    · intro a b c x y r ax by' cr dj un
      exact (Lk.plus (ty _ _ (gm.domain ax) ax) (ty _ _ (gm.domain by') by')
        (ty _ _ (gm.domain cr) cr)).1 (sm _ _ _ _ _ _ (gm.domain ax) (gm.domain by') dj un ax by' cr)
    · intro f a r mf seq ar inc t
      have m' : Maps f w D := fromFn mf (fun _ => Iff.rfl) dom
      refine (co f a r m' (fun i j b c ij _ => inc i j b c ij) seq ar t).trans ⟨?_,?_⟩
      · exact fun ⟨i,b,s,_,ib,bs,ts⟩ => ⟨i,b,s,ib,bs,ts⟩
      · exact fun ⟨i,b,s,ib,bs,ts⟩ => ⟨i,b,s,m'.1.domain ib,ib,bs,ts⟩
  · rintro ⟨fm,zz,sm,co⟩
    have gm : Graph m D := by
      refine ⟨?_,fun x xd => fm.2 x ((dom x).1 xd)⟩
      intro t tm
      obtain ⟨x,y,p,_,o⟩ := fm.1 t tm
      exact ⟨x,y,(dom x).2 p,o⟩
    have ty : ∀ x y, App m x y → FiniteReal w y :=
      fun _ _ h => Lk.real.mpr (IU842.fn.typed fm h).2
    refine ⟨sig,gm,fun x y _ => ty x y,?_,?_,?_⟩
    · intro a x ea ax
      have e := Lk.zf.emptyUnique ea Lk.ez
      subst a
      exact (gm.unique zz ax) ▸ Lk.ez
    · intro a b c x y r _ _ dj un ax by' cr
      exact (Lk.plus (ty _ _ ax) (ty _ _ by') (ty _ _ cr)).2 (sm a b c x y r ax by' cr dj un)
    · intro f a r mf inc seq ar t
      have m' : IU842.fn f (IU842.N w) P := mf.fn (fun _ => Iff.rfl) dom
      refine (co f a r m' seq ar (fun i j b c ij ib jc => inc i j b c ij (mf.1.domain jc) ib jc) t).trans
        ⟨?_,?_⟩
      · exact fun ⟨i,b,s,ib,bs,ts⟩ => ⟨i,b,s,mf.1.domain ib,ib,bs,ts⟩
      · exact fun ⟨i,b,s,_,ib,bs,ts⟩ => ⟨i,b,s,ib,bs,ts⟩

theorem probability {P : M → Prop} (dom : ∀ x, x ∈ᵐ D ↔ P x)
    (law : FiniteLaw w X D m) (unit : MassOne w X m) : IU842.prob z w P X m := by
  obtain ⟨u,xu,one⟩ := unit
  exact ⟨(Lk.law law.1 dom).1 law,u,(Lk.unit (law.2.2.1 X u law.1.1 xu)).1 one,xu⟩

theorem full (p : Power Y D) : SigmaAlgebra w Y D := by
  refine ⟨(p Y).2 (Sub.refl _),fun x h => (p x).1 h,?_,?_⟩
  · intro a _
    obtain ⟨u,d⟩ := Lk.zf.diff Y a
    exact ⟨u,d,(p u).2 (fun x h => ((d x).1 h).1)⟩
  · intro f mf
    obtain ⟨u,h⟩ := Lk.zf.sep (fun x => ∃ i b, i ∈ᵐ w ∧ App f i b ∧ x ∈ᵐ b) Y (by inside)
    refine ⟨u,fun x => (h x).trans ⟨And.right,fun q => ⟨?_,q⟩⟩,(p u).2 (fun x hx => ((h x).1 hx).1)⟩
    obtain ⟨i,b,iw,ib,xb⟩ := q
    exact (p b).1 (mf.2 i b iw ib) x xb

theorem fullLaw (h : IU842.law z w (IU842.allY Y) m) : FullLaw w Y m := by
  obtain ⟨D,p⟩ := Lk.zf.power Y
  exact ⟨D,p,(Lk.law (P := IU842.allY Y) (Lk.full p) p).2 h⟩

end Bridge

end IU844
