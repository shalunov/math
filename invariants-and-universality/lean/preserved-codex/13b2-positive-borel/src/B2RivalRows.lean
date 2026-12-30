import B2RivalAgreement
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

local macro "row_tickets" : tactic => `(tactic| repeat first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.iff | apply relativeTicket.either | apply relativeTicket.eq | apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.pair | apply relativeTicket.succ | apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.neg | apply relativeTicket.imp)


/-- The assignment stock includes every demanded checked row, not
    necessarily all assignments over the larger rank segment. -/
def rowDisplay (V : ZFCModel.{0}) (o e C U E S X δ ν β W N : V.obj) :=
  ∀ c, V.mem c C → ∀ z, V.mem z W →
    ∃ a, V.mem a E ∧ ∃ b, V.mem b E ∧ ∃ y, V.mem y E ∧ ∃ f, V.mem f E ∧
      rowPush V o e U z a ν ∧ rowPush V o e U a b δ ∧ rowPush V o e U b y X ∧
      rowPush V o e U y f β ∧ (V.atPair N c z ↔ V.atPair S c f)

theorem rowDisplay.ticket (V : ZFCModel.{0}) (o e C U E S X δ ν β W N : Nat) :
    relativeTicket V (fun _ s => rowDisplay V (s o) (s e) (s C) (s U) (s E) (s S)
      (s X) (s δ) (s ν) (s β) (s W) (s N)) := by
  unfold rowDisplay rowPush
  row_tickets

theorem rowDisplay.make
    (r : replyReads G H δ X ν β U R N) (s : V.sub (V.app H ν) U)
    (env : ∀ b, V.mem b E ↔ V.Map b V.omega U)
    (w : ∀ z, V.mem z W ↔ V.Map z V.omega (V.app H ν))
    (e : ∀ c z, V.mem c G.C → V.mem z W → (V.atPair N c z ↔ V.atPair T c z)) :
    rowDisplay V V.omega V.empty G.C U E R X δ ν β W T := by
  intro c cc z zw
  have m := (w _).mp zw
  have mu : V.Map z V.omega U := ⟨m.1,fun _ k => ⟨s _ (m.2 _ k).1,(m.2 _ k).2⟩⟩
  obtain ⟨a,b,y,f,ma,mb,my,u,v,d,mf,q,t⟩ := r _ _ cc m
  exact ⟨a,(env _).mpr ma,b,(env _).mpr mb,y,(env _).mpr my,f,(env _).mpr mf,
    (rowPush.read mu).mpr u,(rowPush.read ma).mpr v,(rowPush.read mb).mpr d,
    (rowPush.read my).mpr q,(e _ _ cc zw).symm.trans t⟩

theorem rowDisplay.read
    (h : savedRows G U E R)
    (r : rowDisplay V V.omega V.empty G.C U E R X δ ν β W T)
    (s : V.sub (V.app H ν) U)
    (w : ∀ z, V.mem z W ↔ V.Map z V.omega (V.app H ν))
    (e : ∀ c z, V.mem c G.C → V.mem z W → (V.atPair N c z ↔ V.atPair T c z))
    (t : ∀ c f, V.mem c G.C → V.Map f V.omega U →
      (V.atPair D c f ↔ sharpEMClause G U V.empty D c f)) :
    replyReads G H δ X ν β U D N := by
  intro c z cc m
  have zw := (w _).mpr m
  have mu : V.Map z V.omega U := ⟨m.1,fun _ k => ⟨s _ (m.2 _ k).1,(m.2 _ k).2⟩⟩
  obtain ⟨a,ae,b,be,y,ye,f,fe,p,q,u,v,d⟩ := r _ cc _ zw
  have ma := (h.1 _ ae).1
  have mb := (h.1 _ be).1
  have my := (h.1 _ ye).1
  exact ⟨a,b,y,f,ma,mb,my,(rowPush.read mu).mp p,(rowPush.read ma).mp q,
    (rowPush.read mb).mp u,(h.1 _ fe).1,(rowPush.read my).mp v,
    ((e _ _ cc zw).trans d).trans (h.agree t cc fe)⟩


end IU13B2.Dyadic.InternalTree.Loom
