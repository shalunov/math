import InternalTables1794

/-! Ordinary internal universality. The only variables ranging over sets
in the covering statement are elements of the well-founded world. The
application relation is membership of an ordered pair. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable {τ : Ordinal.{u}} {a b f : Name B}

theorem Access.lookup (c : Access G I) (l : Laws G) (hb : Own M b) (hf : Own M f)
    (h : In G f (space (keys B I) b)) {i : I} (hi : Has M i) (y : World G) :
    Edge l.pairs (value G f hf) (value G _ (c.key i hi)) y ↔
      y = value G _ (c.read f hf i hi).1 := by
  have m := l.maps c.named hb hf h
  have he := (c.read _ hf _ hi).2 (m.reads c)
  refine Quotient.inductionOn y ?_
  rintro ⟨z,hz⟩
  exact ⟨fun hy => value_eq.mpr ((m.reads c).2 _ hi _ hz _ (c.read _ hf _ hi).1 ⟨hy,he⟩),
    fun e => edge_move he (same_refl _) (Same.symm (value_eq.mp e))⟩

variable [Nontrivial I] {X : I → Type u}

namespace Domains
variable (d : Domains G κ X) (s : Indexing G I κ τ)

def args : World G := value G _ d.frame.inputOwn
def rules : World G := value G _ d.frame.decoderOwn
def outputs : World G := value G _ d.tableOwn
def assignments : World G := value G _ d.labelOwn
def lists : World G := value G _ (d.frame.laws.funs _ s.access.named _ d.frame.decoderOwn).1

def siteAt (x : Trace M (Tuple X)) : World G :=
  value G _ (d.site.key _ (d.point x.val x.property))
def faceAt (x : Trace M (Tuple X)) (i : I) : World G :=
  value G _ (d.face.key _ (d.tagKey x.val x.property i))
def argAt (i : I) : World G :=
  value G _ (d.frame.index.key _ (d.frame.all i))
def slotAt (j : Trace M τ.ToType) : World G :=
  value G _ (s.access.key _ (s.inKey j.val j.property))

def Executes (L A F : World G) (j : Trace M τ.ToType) : Prop :=
  ∃ D : World G, Edge d.frame.laws.pairs L (slotAt s j) D ∧
    ∀ x : Trace M (Tuple X), ∃ t y : World G, Belongs t d.args ∧
      Edge d.frame.laws.pairs A (d.siteAt x) y ∧
      (∀ i : I, ∃ v : World G, Edge d.frame.laws.pairs F (d.faceAt x i) v ∧
        Edge d.frame.laws.pairs t (d.argAt i) v) ∧
      Edge d.frame.laws.pairs D t y

def CoversWorld (L : World G) :=
  ∀ A : World G, Belongs A d.outputs → ∃ j : Trace M τ.ToType,
    ∃ F : World G, Belongs F d.assignments ∧ d.Executes s L A F j

def WorldUniversal := ∃ L : World G, Belongs L (d.lists s) ∧ d.CoversWorld s L

variable {L A F : Name B}

theorem executes [Fintype I] (ho : Own M L) (ha : Own M A) (hf : Own M F)
    (hL : In G L (banks B I κ τ)) (hA : In G A (tables B X)) (hF : In G F (labels B X κ))
    (j : Trace M τ.ToType) :
    d.Executes s (value G L ho) (value G A ha) (value G F hf) j ↔ ReadsAt X G L A F j.val := by
  let l := d.frame.laws
  have hm := l.maps d.face.named d.frame.k hf hF
  have hl := (d.labelMaps hf).mpr hm
  have hz := s.access.lookup l d.frame.decoderOwn ho hL (s.inKey _ j.property)
  constructor
  · rintro ⟨D,hD,h⟩ x hx
    rw [(hz D).mp hD] at h
    obtain ⟨t,y,ht,hy,hv,he⟩ := h ⟨x,hx⟩
    rw [(d.site.lookup l d.frame.c ha hA (d.point _ hx) y).mp hy] at he
    induction t using Quotient.inductionOn with
    | _ t =>
      have recov := d.frame.index.recover l d.frame.ext d.frame.k t.property ht
      have eq (i : I) : Same G (Raw.read t.val i) (faceInput X F x i) := by
        obtain ⟨v,hfv,htv⟩ := hv i
        have e₁ := (d.face.lookup l d.frame.k hf hF (d.tagKey _ hx i) v).mp hfv
        have e₂ := (d.frame.index.lookup l d.frame.k t.property ht (d.frame.all i) v).mp htv
        exact value_eq.mp (e₂.symm.trans e₁)
      have e : Same G t.val (graph (faceInput X F x)) := by
        apply Same.trans recov
        unfold Same
        rw [graph_eq]
        exact G.finite _ eq
      exact edge_move he e (same_refl _)
  · intro h
    refine ⟨_,(hz _).mpr rfl,fun x => ?_⟩
    have hu := d.tuple F hf x.val x.property
    let t := faceInput X F x.val
    refine ⟨value G (graph t) (d.frame.index.code _ hu).1,
      value G _ (d.site.read _ ha _ (d.point _ x.property)).1,
      d.tuple_mem hf hl x.property,
      (d.site.lookup l d.frame.c ha hA (d.point _ x.property) _).mpr rfl,
      fun i => ?_,h x.val x.property⟩
    exact ⟨value G (t i) ((d.frame.index.code _ hu).2.1 i (d.frame.all i)),
      (d.face.lookup l d.frame.k hf hF (d.tagKey _ x.property i) _).mpr rfl,
      edge_graph.mpr (same_refl _)⟩

theorem complete_iff [Fintype I] (ho : Own M L) (hl : In G L (banks B I κ τ)) :
    d.CoversWorld s (value G L ho) ↔ CompleteBank X G κ τ L := by
  constructor
  · intro h A ha hA
    obtain ⟨j,F,hF,he⟩ := h (value G _ ha) hA
    induction F using Quotient.inductionOn with
    | _ f => exact ⟨_,j.property,_,f.property,hF,
        (d.executes s ho ha f.property hl hA hF j).mp he⟩
  · intro h A
    refine Quotient.inductionOn A ?_
    rintro ⟨a,ha⟩ hA
    obtain ⟨j,hj,F,hf,hF,he⟩ := h a ha hA
    exact ⟨⟨j,hj⟩,value G _ hf,hF,(d.executes s ho ha hf hl hA hF ⟨j,hj⟩).mpr he⟩

theorem world_iff [Fintype I] : d.WorldUniversal s ↔ Universal X G κ τ := by
  refine Iff.trans ?_ (d.cover_iff s)
  constructor
  · rintro ⟨L,hL,h⟩
    induction L using Quotient.inductionOn with
    | _ w => exact ⟨_,w.property,hL,(d.complete_iff s w.property hL).mp h⟩
  · rintro ⟨L,ho,hL,h⟩
    exact ⟨value G _ ho,hL,(d.complete_iff s ho hL).mpr h⟩

theorem omitted [Fintype I] (hn : ¬Universal X G κ τ) (L : World G) (h : Belongs L (d.lists s)) :
    ∃ A : World G, Belongs A d.outputs ∧ ∀ j : Trace M τ.ToType, ∀ F : World G,
      Belongs F d.assignments → ¬d.Executes s L A F j := by
  by_contra! he
  exact hn ((d.world_iff s).mp ⟨L,h,he⟩)

end Domains

end IU1794.Extension.Internal
end
