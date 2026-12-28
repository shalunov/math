import IU13BSparseLookup
import IU13BSparsePlace

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


variable {S₀ ρ : (s₀.world g).obj}

include z₀ in
theorem extract (tab : DyadicTables T D a s₀.site (s₀.before g) A₀) (i : V.mem a d) (o : V.Ordinal d) (k : Cut V P d J)
    (l : Lookup (s₀.world g) S₀ ((checkInclusion s₀.site (s₀.before g)).j R)
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g)) ρ)
    (c : ∀ v, (s₀.world g).mem v S₀ → Valid (s₀.world g) v) :
    let e := checkInclusion s₀.site (s₀.before g)
    let K := s₀.world g
    Pull K S₀ ρ (projected e (segment V G J)) =
      {v | K.mem v S₀ ∧ v ∈ firstFilter K (s₀.active g A₀)} := by
  intro e K
  have sub : V.sub (V.succ a) d := fun x hx =>
    ((V.mem_succ _ _).mp hx).elim (o.1 _ i _) (fun z => z.symm ▸ i)
  ext b
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,m⟩
    obtain ⟨j,v,x,r,t,eq,n⟩ := (l _ h _).mp m
    have y := (e.mem _ _).mp j
    obtain ⟨H,tr,u⟩ := ground_transitive_cover V R
    obtain ⟨w,_,rfl⟩ := (e.members _ _).mp (Fragment.components (trans_image e tr)
      ((trans_image e tr) _ ((e.mem _ _).mpr (tr _ u _ y)) _ t)).2
    rw [interpret_name s₀.site (s₀.before g)] at eq
    have act := s₀.active_name g A₀ tab (p := p) ⟨hp.1,y⟩ ((e.graph _ _ _).mp t)
    rw [eq] at act
    exact ⟨x,⟨r,act⟩,(factor_first z₀).valid _ (projects z₀ act),c b h,n⟩
  rintro ⟨x,⟨r,p,hp,v,t,u⟩,m⟩
  obtain ⟨b₀,r₀,_,_,_,eq⟩ := (show Triple A₀ ((s₀.before g).name v) from u.1)
  rw [eq] at u
  exact ⟨_,⟨p,⟨hp.1,cut_inside s₀.right k sub _ hp.2⟩,rfl⟩,
    (l _ h _).mpr ⟨(e.mem _ _).mpr hp.2,_,b₀,r₀,(e.graph _ _ _).mpr t,
      (interpret_name s₀.site (s₀.before g) v).trans eq,((first_of_step u).trans m).2.2⟩⟩

end IU13B1.Sparse
