import B2InsideSemantic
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

variable {A D c E n R₀ : V.obj} {N : SharpTruthFrame V U A}

variable {L : Lexicon V}

structure subFrame (N : SharpTruthFrame V U A) (I : V.obj → Prop) (L : Lexicon V) (E : V.obj) : Prop where
  isZF : SharpActualInnerZF V I
  inside : I U
  syntaxFit : lexFit N L
  old : envStock V I U E
  full : ∀ a, V.mem a N.E ↔ V.Map a V.omega U

theorem subFrame.expand (h : subFrame N I L E) (m : V.mem a E) : V.mem a N.E :=
  (h.full a).mpr ((h.old _).mp m).2

theorem subFrame.keep (h : subFrame N I L E) (m : V.mem a E) (hx : V.mem x U)
    (v : V.mem b N.E) (p : sharpAssignmentPush V a b x) : V.mem b E :=
  (h.old b).mpr ⟨h.isZF.pushGraph h.inside hx ((h.old _).mp m).1
    (N.env _ (h.expand m)) (N.env _ v) p,N.env _ v⟩

theorem subFrame.equation (h : subFrame N I L E) (hc : V.mem c L.C) (ha : V.mem a E) :
    V.atPair N.S c a ↔ stepRow L A U E N.S c a := by
  obtain ⟨sc,el,er,ml,mr,mk,l,r,b⟩ := h.syntaxFit
  have cc : V.mem c N.C := sc.symm ▸ hc
  have aa := h.expand ha
  have w := (N.nodes _).mpr ⟨c,a,cc,aa,rfl⟩
  have atom := (N.atomic (V.ordered c a)).trans (and_iff_right w)
  rw [el,er,ml,mr,mk] at atom
  have q := (N.quant (V.ordered c a)).trans (and_iff_right w)
  rw [b] at q
  have nl := N.left
  have nr := N.right
  rw [l] at nl
  rw [r] at nr
  have body := N.body
  rw [b] at body
  refine ((N.truth _).trans (and_iff_right w)).trans ?_
  constructor
  · rintro (v|⟨u,z,t,f,p⟩|⟨v,p⟩)
    · obtain ⟨i,j,m,y⟩ := atom.mp v
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m
      exact .inl y
    · obtain ⟨i,d,s,m,rfl,rd⟩ := (nl.2 _ _ w (sharp_rel_bound nl _ _ t).2).mp t
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m
      obtain ⟨i,e,s,k,rfl,re⟩ := (nr.2 _ _ w (sharp_rel_bound nr _ _ f).2).mp f
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
      exact .inr (.inl ⟨d,(L.less _ _ hc (.inl rd)).1,e,(L.less _ _ hc (.inr (.inl re))).1,rd,re,p⟩)
    obtain ⟨i,j,d,m,x⟩ := q.mp v
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m
    refine .inr (.inr ⟨⟨d,(L.less _ _ hc (.inr (.inr x))).1,x⟩,?_⟩)
    intro i m d x xu g ge pu
    have n := (N.nodes _).mpr ⟨i,g,sc.symm ▸ m,h.expand ge,rfl⟩
    exact p _ ((body _ _ w n).mpr ⟨_,_,_,_,x,rfl,rfl,d,xu,pu⟩)
  rintro (v|⟨d,dc,e,ec,rd,re,p⟩|⟨⟨d,_,t⟩,p⟩)
  · exact .inl (atom.mpr ⟨_,_,rfl,v⟩)
  · have dn := (N.nodes _).mpr ⟨d,a,sc.symm ▸ dc,aa,rfl⟩
    have en := (N.nodes _).mpr ⟨e,a,sc.symm ▸ ec,aa,rfl⟩
    exact .inr (.inl ⟨_,_,(nl.2 _ _ w dn).mpr ⟨_,_,_,rfl,rfl,rd⟩,
      (nr.2 _ _ w en).mpr ⟨_,_,_,rfl,rfl,re⟩,p⟩)
  refine .inr (.inr ⟨q.mpr ⟨_,_,d,rfl,t⟩,?_⟩)
  intro i hi
  have id := (N.children _ _ w (.inr (.inr hi))).1
  obtain ⟨j,e,f,g,x,k,rfl,z,xu,pu⟩ := (body _ _ w id).mp hi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
  obtain ⟨d,g',dc,gE,m⟩ := (N.nodes _).mp id
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m
  exact p _ (sc ▸ dc) z _ xu _ (h.keep ha xu gE pu) pu

end IU13B2.Dyadic.InternalTree.Loom
