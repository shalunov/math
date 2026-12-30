import B2TicketMatch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

theorem patched.preserve (syn : syntaxFor 𝓖 P) (p : ticketProgram V P e k)
    (p' : ticketProgram V P u K) (h : rootedAt V e i C b)
    (d : patched V e i C b a u) (xg : V.mem x 𝓖.E) :
    V.atPair 𝓖.S (ticketNode V e k i) x ↔ V.atPair 𝓖.S (ticketNode V u K i) x := by
  obtain ⟨R,r⟩ := correspondingNodes.graph syn p p' h
  have atom {t A : V.obj} (l : V.Rel 𝓖.C V.omega A (sharpRootRead V t)) :
      ∀ c z, V.atPair R c z → ∀ j, V.atPair A c j ↔ V.atPair A z j := by
    intro c z m j
    obtain ⟨v,y,rfl,rfl⟩ := (r _ _).mp m
    rw [ticket_atom syn p (h.nat y) l,ticket_atom syn p' (h.nat y) l,d.old _ y]
  have kids {t A : V.obj} (ct : V.mem t (sharpChildrenTags V))
      (l : V.Rel 𝓖.C 𝓖.C A (sharpChildRead V t)) : sharpCodeChildMatch V R 𝓖.C 𝓖.C A A := by
    constructor
    · intro c z y m f
      obtain ⟨v,n,rfl,rfl⟩ := (r _ _).mp m
      obtain ⟨j,rfl,jt⟩ := (ticket_child syn p (h.nat n) l).mp f
      have v₀ := (h.closed _ _ _ n jt).2.2 ct
      exact ⟨_,p'.node syn (h.nat v₀),(ticket_child syn p' (h.nat n) l).mpr
        ⟨_,rfl,(d.old _ n _ _).mpr jt⟩,(r _ _).mpr ⟨_,v₀,rfl,rfl⟩⟩
    intro c z y m f
    obtain ⟨v,n,rfl,rfl⟩ := (r _ _).mp m
    obtain ⟨j,rfl,jt⟩ := (ticket_child syn p' (h.nat n) l).mp f
    have t₀ := (d.old _ n _ _).mp jt
    have v₀ := (h.closed _ _ _ n t₀).2.2 ct
    exact ⟨_,p.node syn (h.nat v₀),(ticket_child syn p (h.nat n) l).mpr
      ⟨_,rfl,t₀⟩,(r _ _).mpr ⟨_,v₀,rfl,rfl⟩⟩
  have j := syn
  obtain ⟨_,_,el,er,ml,mr,mk,fl,fr,bd⟩ := j
  have z := sharp_child_tags V
  have m : SharpFrameMatch V 𝓖 𝓖 R b := by
    refine ⟨h.finite,atom el,atom er,atom ml,atom mr,atom mk,?_,kids z.1 fl,kids z.2.1 fr,kids z.2.2 bd⟩
    intro c w l y q
    obtain ⟨v,n,rfl,rfl⟩ := (r _ _).mp l
    have f {t A : V.obj} (s : V.Rel 𝓖.C V.omega A (sharpRootRead V t))
        (a : V.atPair A (ticketNode V e k v) y) :=
      (h.closed _ _ _ n ((ticket_atom syn p (h.nat n) s).mp a)).2.1
    exact q.elim (f el) (fun b => b.elim (f er)
      (fun b => b.elim (f ml) (fun b => b.elim (f mr) (f mk))))
  exact sharp_paired_frame_truth 𝓖 𝓖 m (p.node syn (h.nat h.start))
    (p'.node syn (h.nat h.start)) xg xg ((r _ _).mpr ⟨_,h.start,rfl,rfl⟩) (fun _ _ _ => Iff.rfl)


end IU13B2.Dyadic.InternalTree.Loom
