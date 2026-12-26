import IU1643DRepresent
import RectangleLists
import IU1643Scope

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

theorem ambient_single :
    Single none baseAxes ↔ ∃ d : K × K → K, ∀ f : ℕ → A → K,
      ∃ a : ℕ → K, ∃ b : A → K, ∀ n x, d (a n,b x) = f n x := by
  constructor
  · rintro ⟨D,hD,h⟩
    obtain ⟨d,rfl⟩ := read_host hD
    exact ⟨d,fun f => (raw_equation d f).mp (h _ (guest_map f))⟩
  · rintro ⟨d,h⟩
    refine ⟨_,host_map d,?_⟩
    intro T hT
    obtain ⟨f,rfl⟩ := read_guest hT
    exact (raw_equation d f).mpr (h f)

variable {J : Type}

def writeList (i : J ↪ V) (f : J → K × K → K) :=
  graph i (fun j => writeHost (f j))

theorem list_at (i : J ↪ V) (f : J → K × K → K) (j : J) (d : V) :
    ZFSet.pair (i j) d ∈ writeList i f ↔ writeHost (f j) = d := by
  simp [writeList,graph,ZFSet.mem_range,ZFSet.pair_inj,i.injective.eq_iff]

theorem list_bounds (i : J ↪ V) (f : J → K × K → K) :
    Listing none baseAxes (ZFSet.range i) (writeList i f) := by
  constructor
  · intro z h
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp h
    exact ⟨_,ZFSet.mem_range_self j,_,rfl⟩
  · intro x hx
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hx
    exact ⟨_,(list_at ..).mpr rfl,host_map _,fun e h => ((list_at ..).mp h).symm⟩

theorem from_list (i : J ↪ V) {f : J → K × K → K} (h : ListCovers ℕ A f) :
    CoversAt none baseAxes (ZFSet.range i) (writeList i f) := by
  refine ⟨list_bounds i f,?_⟩
  intro T hT
  obtain ⟨a,rfl⟩ := read_guest hT
  obtain ⟨j,hj⟩ := h a
  exact ⟨_,ZFSet.mem_range_self j,_,(list_at ..).mpr rfl,(raw_equation _ _).mpr hj⟩

theorem to_list (i : J ↪ V) {F : V} (h : CoversAt none baseAxes (ZFSet.range i) F) :
    ∃ f : J → K × K → K, ListCovers ℕ A f := by
  have entry' (j : J) : ∃ d : K × K → K, ∀ e, ZFSet.pair (i j) e ∈ F → e = writeHost d := by
    obtain ⟨v,_,m,u⟩ := h.1.2 _ (ZFSet.mem_range_self j)
    obtain ⟨d,rfl⟩ := read_host m
    exact ⟨d,u⟩
  choose f hf using entry'
  refine ⟨f,fun a => ?_⟩
  obtain ⟨x,hx,v,e,w⟩ := h.2 _ (guest_map a)
  obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hx
  rw [hf j _ e] at w
  exact ⟨j,(raw_equation _ _).mp w⟩

def elements (x : V) : Shrink.{0} ↥x ↪ V :=
  (equivShrink.{0} ↥x).symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

theorem enumerates (q : V) {I : Type} (e : I ≃ Shrink.{0} ↥q) :
    ZFSet.range (e.toEmbedding.trans (elements q)) = q := by
  apply ZFSet.ext
  intro y
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ((equivShrink.{0} ↥q).symm (e x)).property
  · intro h
    exact ⟨e.symm (equivShrink.{0} ↥q ⟨y,h⟩),by simp [elements]⟩

theorem enumerate_self (q : V) : ZFSet.range (elements q) = q :=
  enumerates q (Equiv.refl _)

theorem card_injection {q j : V} (h : q.card ≤ j.card) : ∃ f, Injection q j f := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  have b := write_map (elements q) (elements j) e
  rw [enumerate_self,enumerate_self] at b
  refine ⟨_,b,?_⟩
  intro x hx y hy z hz u v
  rw [← enumerate_self q] at hx hy
  rw [← enumerate_self j] at hz
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨d,rfl⟩ := ZFSet.mem_range.mp hy
  obtain ⟨k,rfl⟩ := ZFSet.mem_range.mp hz
  exact congrArg (elements q) (e.injective (((write_mem ..).mp u).trans ((write_mem ..).mp v).symm))

theorem ambient_minimum (Q : V) (h : ExactList κ₀ ℕ A Q.card) :
    Minimum none baseAxes Q := by
  obtain ⟨⟨J,f,size,hf⟩,low⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.mp size
  constructor
  · have w := from_list (e.toEmbedding.trans (elements Q)) hf
    rw [enumerates] at w
    exact ⟨_,w⟩
  · intro X F hF
    rw [← enumerate_self X] at hF
    obtain ⟨g,hg⟩ := to_list _ hF
    exact card_injection (low _ g hg)

end
end InvariantsUniversality.FixedMoving.Decoder
