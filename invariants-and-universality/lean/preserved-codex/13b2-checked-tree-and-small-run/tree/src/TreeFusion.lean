import TreeDecide
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open FirstTrace IU11121.Forcing

theorem image_graph (h : V.Map f X Y) :
    ∃ Z, Count V X → V.sub Z Y ∧ Count V Z ∧ ∀ z, V.mem z Z ↔ ∃ x, V.mem x X ∧ V.app f x = z := by
  obtain ⟨Z,r⟩ := V.cut Y (push X (V.env f))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
  have eq (z) : V.mem z Z ↔ ∃ x, V.mem x X ∧ V.app f x = z := by
    rw [r]
    constructor
    · exact fun ⟨_,x,m,d⟩ => ⟨x,m,map_at h d⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨(h.2 _ m).1,x,m,(h.2 _ m).2⟩
  have g : V.Map f X Z :=
    ⟨h.1,fun i m => ⟨(eq _).mpr ⟨_,m,rfl⟩,(h.2 i m).2⟩⟩
  exact ⟨_,fun c => ⟨fun _ m => ((r _).mp m).1,
    ZFCModel.trans (Fragment.size_of_range g (fun _ e => (eq _).mp e)) c,eq⟩⟩

/-- A single ground assignment decides one positive witness, or entirely
excludes positive witnesses, at each of the internally many stems. -/
theorem fuse (N Q : V.obj) (k : Count V S) (v : Valid V p) :
    ∃ a, Refines (first V) a p ∧ ∀ s, V.mem s S → Resolved V (pres V).carrier Q N s a := by
  let P := (pres V).carrier
  by_cases n : ∃ x, V.mem x S
  · obtain ⟨_,r⟩ := V.relate S (V.power P) (push P (push Q (V.env N)))
      (fun e => Cone V (e 2) (e 3) (e 4) (e 0) (e 1)) (by
        change V.D (fun e => Cone V (e 5) (e 6) (e 7) (e 0) (e 1))
        unfold Cone
        repeat first | apply dResolved | apply D.every | apply D.iff | apply D.both | apply D.atom)
    change V.Rel S (V.power P) _ (Cone V P Q N) at r
    obtain ⟨w,h,b⟩ := select r (by
      intro s _
      obtain ⟨B,e⟩ := cone V P Q N s
      exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ m => ((e _).mp m).1),e⟩)
    obtain ⟨B,j⟩ := image_graph h
    obtain ⟨_,c,l⟩ := j k
    obtain ⟨i,m⟩ := n
    obtain ⟨f,d⟩ := walk_small (fun _ u => u) (((pres V).valid _).mpr v) c
      ⟨_,(l _).mpr ⟨_,m,rfl⟩⟩
    obtain ⟨a,g⟩ := master_exists d.desc
    refine ⟨a,d.start ▸ g.lower _ V.laws.infinity.1.1,?_⟩
    intro s u
    obtain ⟨j,o,w⟩ := d.meets _ ((l _).mpr ⟨s,u,rfl⟩) (resolve_dense (b _ u))
    exact strengthen (((b s u _).mp w).2) (g.lower _ o).2.2
  exact ⟨p,⟨v,v,fun _ h => h⟩,fun _ m => (n ⟨_,m⟩).elim⟩

end IU13B2.Dyadic.InternalTree
