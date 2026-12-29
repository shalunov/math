import RR.ModelPrice

/-! The name used by the consumer is a single internal field, fixed
before selection of the output. A positive input reader and the reverse
enumeration reduction give the base and degree invariance clauses. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2700000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}
variable {B X Y R r s D E H b : Real M} {g a : Real M → Real M} {p q : Op M}

def name (B : Real M) (q : Op M) (r : Real M) :=
  tape (fun i => bit (readings q B r) (cp i 1))

theorem nameD (B : Real M) (q : Op M) (v : RV A x) :
    RV A (fun z => name B q (x z)) := by
  apply FnV.tape
  exact bitD (runD q (dataD B v.up)) ((Num.norm (V.last _)).cp (Num.const _))

theorem name_field (B : Real M) (q : Op M) :
    Field (fun x => (name B q x).v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega)
    ((V.root M).ord (nameD B q (RV.view (V.root M))).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,rfl⟩
    let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact ⟨r,by change M.ordered r.v (name B q (view M r.v)).v = _; rw [view_eq]⟩
  rintro ⟨X,rfl⟩
  exact ⟨X.v,(M.power_spec _ _).mpr X.sub,by rw [view_eq]⟩

theorem name_eq (u : readings q B r = Listing.graph X) : name B q r = X := by
  have d : Inside (fun i => bit (readings q B r) (cp i 1)) :=
    (Computes.self (bitIn (readings q B r)) |>.ap (ident.pair (kon 1))).1
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,name,d.bit_tape,bit_bool,u,graph_spec,lo_cp,hi_cp]

theorem split_scan (h : Scans X (data B r)) : Scans X B ∧ TLe r X := by
  obtain ⟨P,d,g⟩ := h
  have l : Scans X B := by
    refine ⟨fun i t => P (ev i) t,?_,fun i => ?_⟩
    · exact (d.pre ((ident.left.add ident.left).pair ident.right)).congr (fun _ => by simp [ev])
    change bit B i = 1 ↔ ∃ t, P (plus i i) t
    rw [← g,data,(join_spec B (Listing.graph r) i).1]
  have k : Scans X (Listing.graph r) := by
    refine ⟨fun i t => P (S (ev i)) t,?_,fun i => ?_⟩
    · exact (d.pre ((ident.left.add ident.left).succ.pair ident.right)).congr
        (fun _ => by simp [ev])
    change bit (Listing.graph r) i = 1 ↔ ∃ t, P (S (plus i i)) t
    rw [← g,data,(join_spec B (Listing.graph r) i).2]
  exact ⟨l,scans_graph.mp k⟩

def Names (B : Real M) (q : Op M) (r : Real M) :=
  ∃ X, readings q B r = Listing.graph X ∧ Below (data B r) (Listing.graph X)

theorem name_reads (h : Names B q r) :
    readings q B r = Listing.graph (name B q r) ∧ Scans (name B q r) B ∧ TLe r (name B q r) := by
  obtain ⟨X,d,u⟩ := h
  rw [name_eq d]
  exact ⟨d,split_scan ((scans_graph.mpr (TLe.refl X)).through u)⟩

theorem name_transport (h : Names B q r) (u : Names B q s) (d : TLe r s) :
    TLe (name B q r) (name B q s) := by
  have t := name_reads u
  exact scans_graph.mp ((t.2.1.join_right (graph_le (d.trans t.2.2))).through ⟨q,(name_reads h).1⟩)

theorem name_domain (l : Below (Listing.graph b) B)
    (u : ∀ x, ¬AllOpen D x → Names B q x) :
    (∀ x, ¬AllOpen D x → TLe b (name B q x) ∧ TLe x (name B q x)) ∧
    (∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y →
      degree (name B q x) = degree (name B q y)) := by
  constructor
  · intro x h
    have g := name_reads (u x h)
    exact ⟨scans_graph.mp (g.2.1.through l),g.2.2⟩
  intro x y i j e
  obtain ⟨r,t⟩ := (degree_eq _ _).mp e
  exact (degree_eq _ _).mpr ⟨name_transport (u x i) (u y j) r,name_transport (u y j) (u x i) t⟩

/-- Strictness excludes *every* reduction of R to the base record.
There is no choice of an enumeration pair uniform in the sample. -/
theorem higher_record (u : ∀ x, ¬AllOpen D x → Names B q x)
    (d : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (z : ∀ x, ¬AllOpen E x → TLe (name B q x) (g x) ∧ ¬TLe (g x) (name B q x))
    (s : Positive (fun x => ¬AllOpen E x ∧ Recovers g R x)) :
    ¬Below R B := by
  obtain ⟨k,t⟩ := s
  intro c
  apply t
  obtain ⟨W,g⟩ := mark_set (M:=M) (fun _ _ => False)
    (((V.root M).eq (V.root M)).neg.congr (fun _ => by simp))
  refine ⟨W,(bound_iff _ _).mpr ?_,?_⟩
  · intro n
    have e : charge W k n = 0 :=
      (Card.zero (P:=Hit W k n) (fun _ ⟨_,_,_,_,l,_⟩ => (g _ _).mp l)).value
    rw [e,zero_stretch]
    exact zle _
  rintro x ⟨a,b⟩
  have f := name_reads (u x (d x a))
  exact (exclude_record b f.2.2 (z x a).1 (z x a).2 f.2.1 c).elim

end RR.Internal.Consumer
