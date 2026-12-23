module
public import OpenPacketOrderExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenMenu.Relabel
open PacketCut PacketJoin MenuCut CountablePackets Unfold
noncomputable section
variable {X B Y D : Type u} (S : System X B) (e : X ≃ Y) (t : B ≃ D)

def system : System Y D where
  members a := e.symm ⁻¹' S.members (t.symm a)
  piece a := (S.piece (t.symm a)).comap e.symm
  supported h := S.supported h

def pieceIso (a : B) : S.piece a ≃g (system S e t).piece (t a) where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    change (S.piece (t.symm (t a))).Adj (e.symm (e x)) (e.symm (e y)) ↔ _
    rw [t.symm_apply_apply,e.symm_apply_apply,e.symm_apply_apply]

def graphIso : S.graph ≃g (system S e t).graph where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      obtain ⟨a,ha⟩ := iSup_adj.mp h
      change (S.piece (t.symm a)).Adj (e.symm (e x)) (e.symm (e y)) at ha
      rw [e.symm_apply_apply,e.symm_apply_apply] at ha
      exact iSup_adj.mpr ⟨t.symm a,ha⟩
    · intro h
      obtain ⟨a,ha⟩ := iSup_adj.mp h
      exact iSup_adj.mpr ⟨t a,(pieceIso S e t a).toHom.map_adj ha⟩

theorem member_iff (a : B) (x : X) : e x ∈ (system S e t).members (t a) ↔ x ∈ S.members a := by
  change e.symm (e x) ∈ S.members (t.symm (t a)) ↔ _
  rw [e.symm_apply_apply,t.symm_apply_apply]

def memberEquiv (a : B) : S.members a ≃ (system S e t).members (t a) :=
  e.subtypeEquiv (fun x => (member_iff S e t a x).symm)

def map : S.Map (system S e t) where
  point := e.toEmbedding
  tag := t.toEmbedding
  mapMem := fun {a x} h => (member_iff S e t a x).mpr h
  mapEdge := fun {a _ _} h => (pieceIso S e t a).toHom.map_adj h
  reflectEdge := fun {a _ _} _ _ h => (pieceIso S e t a).map_rel_iff.mp h

theorem onto : OntoMembers (map S e t) := by
  intro a
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact (member_iff S e t a y).trans ⟨fun h => ⟨y,h,rfl⟩,
    fun ⟨z,hz,h⟩ => (e.injective h) ▸ hz⟩

def incidenceIso : S.incidence ≃g (system S e t).incidence where
  toEquiv := Equiv.sumCongr e t
  map_rel_iff' := by
    rintro (x|a) (y|b)
    · rfl
    · exact member_iff S e t b x
    · exact member_iff S e t a y
    · rfl

theorem connected (h : S.incidence.Preconnected) : (system S e t).incidence.Preconnected := by
  intro x y
  let f := incidenceIso S e t
  exact (f.apply_symm_apply x) ▸ (f.apply_symm_apply y) ▸ (h (f.symm x) (f.symm y)).map f.toHom

theorem acyclic (h : CycleFree S.incidence) : CycleFree (system S e t).incidence :=
  fun _ w hW => h (w.map (incidenceIso S e t).symm.toHom)
    (hW.map (incidenceIso S e t).symm.injective)

theorem support_iff {F : SimpleGraph X} {K : SimpleGraph Y} (f : F ≃g K) (x : X) :
    f x ∈ K.support ↔ x ∈ F.support := by
  change (∃ y, K.Adj (f x) y) ↔ (∃ y, F.Adj x y)
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨f.symm y,f.map_rel_iff.mp (by rwa [f.apply_symm_apply])⟩
  · rintro ⟨y,hy⟩
    exact ⟨f y,f.toHom.map_adj hy⟩

def supportIso {F : SimpleGraph X} {K : SimpleGraph Y} (f : F ≃g K) :
    F.induce F.support ≃g K.induce K.support where
  toEquiv := f.toEquiv.subtypeEquiv (fun x => (support_iff f x).symm)
  map_rel_iff' := f.map_rel_iff

theorem graph_full (x : X) : FillsStar S.graph (system S e t).graph (map S e t).point x := by
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  constructor
  · rintro ⟨w,hw,h⟩
    have he : w = z := e.injective h
    subst w
    exact (graphIso S e t).toHom.map_adj hw
  · intro h
    exact ⟨z,(graphIso S e t).map_rel_iff.mp h,rfl⟩

theorem weight (x r : X) (h : S.incidence.Preconnected) (hF : CycleFree S.incidence) :
    outgoingWeight S (incoming (root:=r) (hConn:=h)) x =
      outgoingWeight (system S e t) (incoming (root:=e r) (hConn:=connected S e t h)) (e x) := by
  exact Cardinal.mk_congr (outgoingOfFullStar (map S e t)
    (incoming (root:=r) (hConn:=h)) (incoming (root:=e r) (hConn:=connected S e t h))
    (acyclic S e t hF) x
    (incoming_respects_rooted_map (map S e t) r h (connected S e t h)
      (acyclic S e t hF) x)
    (graph_full S e t x))

def asSmall {b : Cardinal.{u}} {V : Type u} (h : Cardinal.mk V ≤ b) :
    V ≃ (Set.range (((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType b).symm)).some) :
      Set b.ord.ToType) :=
  Equiv.ofInjective _ ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType b).symm)).some.injective

#print axioms graphIso
#print axioms weight
#print axioms asSmall

end
end IU.Root.BlockIncidence.OpenMenu.Relabel
