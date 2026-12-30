import B2BoundTest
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
variable {s₀ : SharpTruthFrame V X B} {g₀ : V.obj} {a₀ b₀ i₀ t₀ j₀ : Nat}

theorem markedCut.bound (h : markedCut V B X i) (o : V.Ordinal i) (u : i ≠ V.empty)
    (x : V.mem γ X) (d : V.mem γ B) (a : V.Ordinal γ)
    (b : V.mem Z X) (cap : V.sub B Z) : V.mem γ i := by
  classical
  obtain ⟨A,Y,_,l,sub,t⟩ := h
  obtain ⟨F,f,q⟩ := l
  have ord := sharp_marked_stage_ordinals o f _ q
  have tr := sharp_marked_stage_transitive o (show relativeLast V (sharpMarkedDefBase V A) i Y from
    ⟨F,f,q⟩)
  obtain ⟨j,r,_⟩ := V.laws.foundation i u
  have y := (ord _ (ord_mem o r)).mpr r
  obtain ⟨s,vs⟩ := markedFrame.exists_table V Y A
  obtain ⟨w,vw⟩ := markedFrame.exists_table V X B
  obtain ⟨P,e,k,p⟩ := cutProgram.make V
  have agree (n : Nat) (g) (m : V.Map g V.omega Y) :
      readsMark V e k s.S g n ↔ readsMark V e k w.S g n :=
    t s w vs vw _ (p.code vs n) (p.code vw n) g m
  have up (g) (m : V.Map g V.omega Y) : V.mem g w.E :=
    (vw.2 _).mpr ⟨m.1,fun _ j => ⟨sub _ (m.2 _ j).1,(m.2 _ j).2⟩⟩
  have yes : ∃ z, V.mem z Y ∧ ∀ y, V.mem y Y → V.mem y A → V.mem y z := by
    obtain ⟨g,m,_⟩ := constant_assignment y
    by_contra no
    have r := (agree 0 _ m).mp ((p.outside vs ((vs.2 _).mpr m)).mpr no)
    exact (p.outside vw (up _ m)).mp r ⟨Z,b,fun _ _ l => cap _ l⟩
  obtain ⟨z,v,j⟩ := yes
  obtain ⟨g,m,r⟩ := constant_assignment v
  have t := (p.inside vs ((vs.2 _).mpr m)).mpr (by rw [r]; exact j)
  have e := (p.inside vw (up _ m)).mp ((agree 2 _ m).mp t) γ x d
  rw [r] at e
  exact (ord _ a).mp (tr _ v _ e)

theorem goodMarkedSet.endpoint (h : goodMarkedSet V κ (V.adjoin B γ) X J)
    (a : Inaccessible V κ) (l : V.mem γ κ) (c : V.sub B γ)
    (m : V.mem i J) (u : i ≠ V.empty) : V.mem γ i := by
  obtain ⟨F,f,s⟩ := h.level
  have r := sharp_marked_stage_ordinals a.1.1 f _ s
  have o := ord_mem a.1.1 l
  have n := inaccessible_succ_mem a l
  refine (h.cuts _ m).bound (ord_mem a.1.1 (h.ordinals _ m)) u ((r _ o).mpr l)
    ((V.adjoin_iff _ _ _).mpr (.inr rfl)) o ((r _ (ord_mem a.1.1 n)).mpr n) ?_
  exact fun _ v => (V.mem_succ _ _).mpr (((V.adjoin_iff _ _ _).mp v).imp (fun t => c _ t) id)


end IU13B2.Dyadic.InternalTree.Loom
