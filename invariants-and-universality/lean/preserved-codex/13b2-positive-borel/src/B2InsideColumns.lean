import B2InsideScope
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

variable {A D L c : V.obj} {N : SharpTruthFrame V U A}

def columnFor (N : SharpTruthFrame V U A) (c a x : V.obj) :=
  ∃ t, V.mem t N.E ∧ sharpAssignmentPush V a t x ∧ V.mem (V.ordered c t) N.S

theorem columnFor.truth (ha : V.mem a N.E) (ht : V.mem b N.E)
    (q : sharpAssignmentPush V a b x) :
    columnFor N c a x ↔ V.mem (V.ordered c b) N.S := by
  constructor
  · rintro ⟨t,m,p,d⟩
    exact sharp_assignment_push_unique (N.env _ ha) (N.env _ m) (N.env _ ht) p q ▸ d
  exact fun r => ⟨_,ht,q,r⟩

theorem parserOn.matchColumn (s : parserOn N D) (h : SharpActualInnerZF V I)
    (u : I U) (env : ∀ f, V.mem f N.E ↔ V.Map f V.omega U)
    (hc : V.mem c N.C) (ha : V.mem a N.E) :
    ∃ b, I b ∧ V.mem b N.E ∧ ∀ x, V.mem x U →
      (columnFor N c a x ↔ columnFor N c b x) := by
  obtain ⟨R,n,z,cr⟩ := s.bound hc
  obtain ⟨b,d,k,t⟩ := h.padded u z.normEn (N.env a ha)
  have hb := (env b).mpr k
  refine ⟨b,d,hb,?_⟩
  intro x hx
  obtain ⟨f,m,l⟩ := N.closure a x ha hx
  obtain ⟨g,r,p⟩ := N.closure b x hb hx
  have step := sharp_prefix_push (N.env a ha) (N.env _ m) (N.env _ r) z.normEn l p t
  exact (columnFor.truth ha m l).trans
    ((sharp_paired_frame_truth N N z hc hc m r cr step).trans (columnFor.truth hb r p).symm)

def outputColumns (N : SharpTruthFrame V U A) (I : V.obj → Prop) (W : V.obj) :=
  ∀ z, V.mem z W ↔ ∃ c, V.mem c N.C ∧ ∃ a, I a ∧ V.Map a V.omega U ∧
    ∀ x, V.mem x z ↔ V.mem x U ∧ columnFor N c a x

theorem inner_columns (h : SharpActualInnerZF V I) (u : I U) (A : V.obj) :
    ∃ (D : V.obj) (N : SharpTruthFrame V U A) (W : V.obj),
      parserOn N D ∧ sharpLiteralMarkedDef V A U W ∧
      (∀ f, V.mem f N.E ↔ V.Map f V.omega U) ∧ outputColumns N I W := by
  obtain ⟨D,N,Entry,W,s,r,e,m,w⟩ := sharp_native_parser_frame V U A
  have read (c a x) (hc : V.mem c N.C) (ha : V.mem a N.E) (xu : V.mem x U) :
      (∃ d, V.atPair Entry (V.ordered (V.ordered c a) x) d ∧ V.mem d N.S) ↔
        columnFor N c a x := by
    obtain ⟨t,v,l⟩ := N.closure a x ha xu
    exact (sharp_row_read_after_push N m hc ha v xu l).trans (columnFor.truth ha v l).symm
  refine ⟨D,N,W,s,r,e,fun z => (w z).trans ?_⟩
  constructor
  · rintro ⟨i,k,b⟩
    obtain ⟨c,a,hc,ha,rfl⟩ := (N.nodes _).mp k
    obtain ⟨l,p,d,q⟩ := parserOn.matchColumn s h u e hc ha
    exact ⟨c,hc,l,p,N.env _ d,fun x => (b x).trans
      (and_congr_right fun xu => (read _ _ _ hc ha xu).trans (q x xu))⟩
  rintro ⟨c,hc,a,_,k,b⟩
  have ha := (e a).mpr k
  exact ⟨_,(N.nodes _).mpr ⟨_,_,hc,ha,rfl⟩,fun x => (b x).trans
    (and_congr_right fun xu => (read _ _ _ hc ha xu).symm)⟩

end IU13B2.Dyadic.InternalTree.Loom
