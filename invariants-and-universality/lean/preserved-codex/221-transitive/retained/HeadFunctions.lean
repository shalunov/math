import IU823Degrees

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- A presentation of an actual set in M, with distinct codes. -/
structure SortM (Z : TransitiveZF M) (α : Type) extends Box Z α where
  inj : Injective toBox.c

variable {A : SortM Z α} {B : SortM Z β} {T : Box Z γ}

/-- The full internal function space. -/
structure MapM (A : SortM Z α) (B : SortM Z β) where
  fn : α → β
  coded : V A.toBox (fun x => B.c (fn x))

instance : CoeFun (MapM A B) (fun _ => α → β) := ⟨MapM.fn⟩

def graph (A : SortM Z α) (B : SortM Z β) (f : α → β) :=
  ZFSet.range fun a => pair (A.c a) (B.c (f a))

theorem atGraph (f : α → β) (x : α) (y : U) :
    pair (A.c x) y ∈ graph A B f ↔ y = B.c (f x) := by
  rw [graph,ZFSet.mem_range]
  constructor
  · rintro ⟨a,e⟩
    obtain ⟨h,k⟩ := ZFSet.pair_injective e
    obtain rfl := A.inj h
    exact k.symm
  · rintro rfl
    exact ⟨x,rfl⟩

theorem graph_iff (f : α → β) :
    graph A B f ∈ M ↔ V A.toBox (fun x => B.c (f x)) :=
  ⟨fun h => ⟨_,h,atGraph f⟩,fun h => ((V.self _).pairing h).image⟩

theorem map_ext {f g : MapM A B} (h : ∀ a, f a = g a) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

def functional (A : SortM Z α) (B : SortM Z β) (s : U) :=
  ∀ x : α, ∃ y : β, ∀ z : β, pair (A.c x) (B.c z) ∈ s ↔ B.c z = B.c y

theorem codedFunctional (A : SortM Z α) (B : SortM Z β) :
    D (A.toBox.prod B.toBox).sub (fun s => functional A B s.val) := by
  let S := (A.toBox.prod B.toBox).sub
  let X := S.prod A.toBox
  let Y := X.prod B.toBox
  have u := (V.fst S A.toBox).up B.toBox |>.up B.toBox
  have x := (V.snd S A.toBox).up B.toBox |>.up B.toBox
  have y := (V.snd X B.toBox).up B.toBox
  have z := V.snd Y B.toBox
  exact D.each A.toBox (D.some B.toBox (D.each B.toBox
    (((x.pairing z).mem u).iff (z.eq y))))

def maps (A : SortM Z α) (B : SortM Z β) : SortM Z (MapM A B) where
  toBox := Box.make Z (fun f => graph A B f.fn) (by
    apply Box.of_equiv (codedFunctional A B)
    intro t
    constructor
    · rintro ⟨s,h,rfl⟩
      choose f hf using h
      have e : graph A B f = s.val := by
        apply ZFSet.ext
        intro w
        constructor
        · intro hw
          obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hw
          exact (hf a _).mpr rfl
        · intro hw
          obtain ⟨⟨a,b⟩,rfl⟩ := ((A.toBox.prod B.toBox).spec _).mp (s.property.2 hw)
          exact (atGraph f a _).mpr ((hf a b).mp hw)
      exact ⟨⟨f,(graph_iff f).mp (e.symm ▸ s.property.1)⟩,e⟩
    · rintro ⟨f,rfl⟩
      have sub : graph A B f.fn ⊆ (A.toBox.prod B.toBox).set := by
        intro t ht
        obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp ht
        exact ((A.toBox.prod B.toBox).spec _).mpr ⟨(a,f a),rfl⟩
      exact ⟨⟨_,(graph_iff f.fn).mpr f.coded,sub⟩,
        fun x => ⟨f x,fun _ => atGraph f.fn x _⟩,rfl⟩)
  inj := by
    intro f g h
    change graph A B f.fn = graph A B g.fn at h
    apply map_ext
    intro a
    apply B.inj
    apply (atGraph g.fn a _).mp
    rw [← h]
    exact (atGraph f.fn a _).mpr rfl

theorem evalM {f : γ → MapM A B} {x : γ → α}
    (hf : V T (fun t => (maps A B).c (f t))) (hx : V T (fun t => A.c (x t))) :
    V T (fun t => B.c (f t (x t))) := by
  apply V.by_graph B.toBox (fun t => (B.toBox.spec _).mpr ⟨_,rfl⟩)
  exact (((hx.up B.toBox).pairing (V.snd T B.toBox)).mem
    (hf.up B.toBox)).congr fun t => atGraph (f t.1).fn (x t.1) _

theorem curryM {f : γ → MapM A B}
    (hf : V (T.prod A.toBox) (fun t => B.c (f t.1 t.2))) :
    V T (fun t => (maps A B).c (f t)) := by
  apply V.subset (A.toBox.prod B.toBox)
  · intro t u hu
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hu
    exact ((A.toBox.prod B.toBox).spec _).mpr ⟨(x,f t x),rfl⟩
  let P := A.toBox.prod B.toBox
  have h := V.snd T P
  have x := (V.fst A.toBox B.toBox).comp (r:=Prod.snd) h
  have y := (V.snd A.toBox B.toBox).comp (r:=Prod.snd) h
  have v := hf.comp (r:=fun t : γ × (α × β) => (t.1,t.2.1)) ((V.fst T P).pairing x)
  exact (y.eq v).congr fun t => (atGraph (f t.1).fn t.2.1 _).symm

end InternalRHead
