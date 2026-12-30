import IU13BNativeRule5FrozenQuant
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5.Scope
open HistoryMark _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}

/-- Direct Tarski on any substock whose local and global name values
are in H. The original evaluator S and its full domain are unchanged.
Use Part = Names when all dictionary values are in H. -/
theorem direct_of_frozen
    {U H P Raw Names Part Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy
      LF RF BF E D Atomic Left Right Q Body S : V.obj}
    (sy : Syntax V P Raw) (tr : V.isTrans U) (ru : V.sub Raw U)
    (prod : V.Product Raw Names Codes) (sub : V.sub Part Names)
    (valid : ∀ m, V.mem m Part → ∀ j x, V.atPair m j x ∨ V.atPair Global j x → V.mem x H)
    (el : V.Rel Raw V.omega EL (fun c a => rootOperand V c (tag V 0) a))
    (er : V.Rel Raw V.omega ER (fun c a => rootOperand V c (tag V 1) a))
    (ml : V.Rel Raw V.omega ML (fun c a => rootOperand V c (tag V 2) a))
    (mr : V.Rel Raw V.omega MR (fun c a => rootOperand V c (tag V 3) a))
    (mk : V.Rel Raw V.omega Mk (fun c a => rootOperand V c (tag V 4) a))
    (fl : V.Rel Raw Raw Fl (fun c d => rootChild V c (tag V 5) d))
    (fr : V.Rel Raw Raw Fr (fun c d => rootChild V c (tag V 6) d))
    (bd : V.Rel Raw Raw Bdy (fun c d => rootChild V c (tag V 7) d))
    (leftEdges : V.Rel Codes Codes LF (frozenPacketEdge V Fl))
    (rightEdges : V.Rel Codes Codes RF (frozenPacketEdge V Fr))
    (bodyEdges : V.Rel Codes Codes BF (frozenPacketEdge V Bdy))
    (env : ∀ g, V.mem g E ↔ V.Map g V.omega H)
    (nodes : V.Product Codes E D)
    (atomic : ∀ p, V.mem p Atomic ↔ V.mem p D ∧ ∃ c m g,
        p = V.ordered (V.ordered c m) g ∧ globalFrozenAtomic V EL ER ML MR Mk Par Var Global m c g)
    (left : V.Rel D D Left (fun p q => ∃ c b e,
        p = V.ordered c e ∧ q = V.ordered b e ∧ V.atPair LF c b))
    (right : V.Rel D D Right (fun p q => ∃ c b e,
        p = V.ordered c e ∧ q = V.ordered b e ∧ V.atPair RF c b))
    (quant : ∀ p, V.mem p Q ↔ V.mem p D ∧
      (∃ c e b, p = V.ordered c e ∧ V.atPair BF c b))
    (bound : ∀ p q, V.mem p D → V.atPair Body p q → V.mem q D)
    (body : ∀ p q, V.mem p D → V.mem q D →
      (V.atPair Body p q ↔ ∃ c b e t x, p = V.ordered c e ∧ q = V.ordered b t ∧
        V.atPair BF c b ∧ V.mem x H ∧ sharpAssignmentPush V e t x))
    (truth : ∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V Atomic Left Right Q Body S p) :
    DirectTarski V U H (tag V 2) (tag V 3) (tag V 4) (tag V 5) (tag V 6) (tag V 7)
      Par Var Global Raw Part S := by
  intro c m g cr mp gm
  have mn := sub _ mp
  have ge := (env _).mpr gm
  have pc := (prod _).mpr ⟨_,_,cr,mn,rfl⟩
  have nc := (nodes _).mpr ⟨_,_,pc,ge,rfl⟩
  have atom := frozen_atomic_iff (Par:=Par) (Var:=Var) tr ru cr gm (valid m mp) el er ml mr mk
  have l := frozen_branch_iff tr ru prod nodes cr mn ge fl leftEdges left
  have r := frozen_branch_iff tr ru prod nodes cr mn ge fr rightEdges right
  have q := frozen_quant_iff (S:=S) sy tr ru prod env nodes cr mn gm bd bodyEdges quant bound body
  constructor
  · intro h
    rcases ((truth _).mp h).2 with a|⟨x,y,xl,yr,p⟩|b
    · obtain ⟨_,_,_,eq,at'⟩ := ((atomic _).mp a).2
      obtain ⟨eq',rfl⟩ := ordered_inj (M:=V) eq
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq'
      exact .inl (atom.mp at')
    · obtain ⟨i,ir,rfl,li⟩ := (l _).mp xl
      obtain ⟨j,jr,rfl,rj⟩ := (r _).mp yr
      exact .inr (.inl ⟨i,ir,j,jr,li,rj,p⟩)
    · exact .inr (.inr (q.mp b))
  · intro h
    apply (truth _).mpr
    refine ⟨nc,?_⟩
    rcases h with a|⟨i,ir,j,jr,li,rj,p⟩|b
    · exact .inl ((atomic _).mpr ⟨nc,_,_,_,rfl,atom.mpr a⟩)
    · exact .inr (.inl ⟨_,_,(l _).mpr ⟨i,ir,rfl,li⟩,(r _).mpr ⟨j,jr,rfl,rj⟩,p⟩)
    · exact .inr (.inr (q.mpr b))

end IU13B1.RankClock.Rule5.Scope
