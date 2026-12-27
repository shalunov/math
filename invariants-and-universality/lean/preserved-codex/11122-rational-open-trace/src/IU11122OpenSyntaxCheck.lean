import IU11122RetainedPositionLookup

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {x y c S i K H l r p n e L U : V.obj}

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem check_open_pad : ι (openPad V) = openPad 𝓔 :=
  old_ordered P gen V.empty V.empty

theorem check_open_pair (l r : V.obj) :
    ι (openPair V l r) = openPair 𝓔 (ι l) (ι r) := by
  have inner : ι (V.ordered l r) = (𝓔).ordered (ι l) (ι r) := old_ordered P gen l r
  have outer : ι (openPair V l r) = (𝓔).ordered (ι V.one) (ι (V.ordered l r)) :=
    old_ordered P gen _ _
  rw [outer,inner,check_tag_one P gen]
  rfl

theorem lessQ_check_iff (hl : SignedQ V l) (hr : SignedQ V r) :
    LessQ 𝓔 (ι l) (ι r) ↔ LessQ V l r := by
  have lt := signedLT_check P gen hl hr
  exact ⟨fun a => lessQ_iff.mpr ⟨hl,hr,lt.mp (lessQ_iff.mp a).2.2⟩,
    fun a => lessQ_iff.mpr ⟨signedQ_check P gen hl,signedQ_check P gen hr,
      lt.mpr (lessQ_iff.mp a).2.2⟩⟩

theorem check_open_mark (hi : OpenMark V i) : OpenMark 𝓔 (ι i) := by
  rcases hi with rfl|⟨l,r,rfl,lt⟩
  · exact .inl (check_open_pad P gen)
  obtain ⟨hl,hr,_⟩ := lessQ_iff.mp lt
  exact .inr ⟨ι l,ι r,check_open_pair P gen _ _,(lessQ_check_iff P gen hl hr).mpr lt⟩

/-- Every possible tag in the extension comes from the original syntax.
Both raw endpoint codes are recovered before comparing their order. -/
theorem open_mark_from_ground {a : (𝓔).obj} (ha : OpenMark 𝓔 a) :
    ∃ i, OpenMark V i ∧ ι i = a := by
  rcases ha with rfl|⟨u,v,rfl,lt⟩
  · exact ⟨_,.inl rfl,check_open_pad P gen⟩
  obtain ⟨hu,hv,_⟩ := lessQ_iff.mp lt
  obtain ⟨l,hl,rfl⟩ := signed_old P gen hu
  obtain ⟨r,hr,rfl⟩ := signed_old P gen hv
  exact ⟨_,.inr ⟨l,r,rfl,(lessQ_check_iff P gen hl hr).mp lt⟩,check_open_pair P gen l r⟩

theorem check_open_catalog (cat : OpenCatalog V K) : OpenCatalog 𝓔 (ι K) := by
  intro a
  constructor
  · intro ma
    obtain ⟨i,mi,rfl⟩ := (old_members P gen K _).mp ma
    exact check_open_mark P gen ((cat i).mp mi)
  intro ha
  obtain ⟨i,hi,rfl⟩ := open_mark_from_ground P gen ha
  exact (old_iff P gen i K).mpr ((cat i).mpr hi)

theorem open_catalog_eq {K' : (𝓔).obj} (cat : OpenCatalog V K)
    (fresh : OpenCatalog 𝓔 K') : ι K = K' :=
  (𝓔).laws.ext _ _ (fun i => (check_open_catalog P gen cat i).trans (fresh i).symm)

/-- Only the list of syntax is checked. The last clause accounts for
every internal position of the extension, even in a nonstandard model. -/
theorem check_open_recipe {K' : (𝓔).obj} (cat : OpenCatalog V K)
    (fresh : OpenCatalog 𝓔 K') (mp : V.Map p V.omega K) :
    (𝓔).Map (ι p) (𝓔).omega K' ∧
    (∀ n, V.mem n V.omega → (𝓔).app (ι p) (ι n) = ι (V.app p n)) ∧
    ∀ m, (𝓔).mem m (𝓔).omega →
      ∃ n, V.mem n V.omega ∧ ι n = m ∧ (𝓔).app (ι p) m = ι (V.app p n) := by
  have mc := check_map P gen mp
  rw [old_omega P gen,open_catalog_eq P gen cat fresh] at mc
  refine ⟨mc,fun _ mn => check_app P gen mp mn,?_⟩
  intro m mm
  obtain ⟨n,mn,rfl⟩ := (old_members P gen V.omega _).mp mm
  exact ⟨n,mn,rfl,check_app P gen mp mn⟩

end
end IU11122
