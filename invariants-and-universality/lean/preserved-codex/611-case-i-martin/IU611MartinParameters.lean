import IU611MartinDecoding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- A single set of ordinals suffices in every local universe for
the entire raw infinity-Borel tree and all its terminal labels. -/

variable {u : M.obj}

theorem untag (ht : M.isTrans t) (hu : Inner M t u) (hk : M.Ordinal k)
    (h : ∀ i, M.mem i a ↔ ∃ j, M.mem j u ∧ Encode M k i j) :
    Inner M t a := by
  let N := model ht
  haveI : ZF N := modelZF ht
  let j := inc ht
  let U : N.obj := ⟨_,hu⟩
  let K : N.obj := ⟨_,innerOrdinal ht hk⟩
  obtain ⟨v,hv⟩ := separate U (P:=fun x => ∃ y, Encode N K y x)
    (by repeat' first | apply D.encode | foStep)
  obtain ⟨A,g⟩ := replace v (R:=fun x y => Encode N K y x)
    (by apply D.encode <;> repeat' foStep)
    (fun x hx => by obtain ⟨_,e⟩ := ((hv _).mp hx).2;exact ⟨_,e,fun _ k => (k.inj e).2⟩)
  have eq : j.up A = a := by
    apply z.ext
    intro i
    rw [j.members,h]
    constructor
    · rintro ⟨_,m,rfl⟩
      obtain ⟨_,p,e⟩ := (g _).mp m
      exact ⟨_,j.mem.mpr ((hv _).mp p).1,encodeUp j e⟩
    rintro ⟨_,m,e⟩
    obtain ⟨x,hx,rfl⟩ := (j.members _ U).mp m
    let Y : N.obj := ⟨_,innerOrdinal ht (digitsOrd e).2⟩
    have l := encodeDown ht K Y x e
    exact ⟨_,(g _).mpr ⟨_,(hv _).mpr ⟨hx,_,l⟩,l⟩,rfl⟩
  exact eq ▸ (show Inner M t (j.up A) from A.property)

theorem tagsInside (ht : M.isTrans t) (hu : Inner M t u) (h : Tag M a b u)
    (oa : Ordinals M a) (ob : Ordinals M b) : Inner M t a ∧ Inner M t b :=
  ⟨untag ht hu (emptyOrdinal M) (h.first oa),
    untag ht hu (succOrdinal (emptyOrdinal M)) (h.second ob)⟩

def Packet (M : Sets.{u}) (u d b l f n : M.obj) :=
  ∃ i j k m x y w, ExactArchive M i b ∧ ExactArchive M j l ∧
    ExactArchive M k f ∧ ExactArchive M m n ∧ Tag M i j x ∧ Tag M k m y ∧
    Tag M x y w ∧ Tag M d w u

theorem packetOfTree (h : SyntaxTree M d b l f n) :
    ∃ u, Ordinals M u ∧ Packet M u d b l f n := by
  obtain ⟨o,_,p,_,_,sub,nb,g,leaf,_⟩ := h
  have e (s) (hs : M.mem s b) := wordExpress o (p _ hs)
  obtain ⟨_,i⟩ := exactArchive e
  obtain ⟨_,j⟩ := exactArchive (a:=l) (fun _ hs => e _ (sub _ hs))
  obtain ⟨_,m⟩ := exactArchive (a:=n) (fun _ hs => e _ (nb _ hs))
  obtain ⟨_,k⟩ := exactArchive (a:=f) (by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := g.1 _ hx
    exact (e _ (sub _ hs)).ordered (wordExpress (omegaOrdinal M) (leaf _ hs).1))
  obtain ⟨_,x⟩ := tagExists i.1.1 j.1.1
  obtain ⟨_,y⟩ := tagExists k.1.1 m.1.1
  obtain ⟨_,w⟩ := tagExists x.ord y.ord
  obtain ⟨_,u⟩ := tagExists (u:=d) (fun _ hi => memberOrd o hi) w.ord
  exact ⟨_,u.ord,_,_,_,_,_,_,_,i,j,k,m,x,y,w,u⟩

omit z in
theorem Packet.tree (p : Packet M u d b l f n) : TreeParameter M u d b l f n := by
  obtain ⟨_,_,_,_,_,_,_,i,j,k,m,x,y,w,v⟩ := p
  exact ⟨_,_,_,_,_,_,_,i.1,j.1,k.1,m.1,x,y,w,v⟩

theorem Packet.inside (p : Packet M u d b l f n) (ht : M.isTrans t)
    (hu : Inner M t u) (o : M.Ordinal d) :
    Inner M t d ∧ Inner M t b ∧ Inner M t l ∧ Inner M t f ∧ Inner M t n := by
  obtain ⟨_,_,_,_,_,_,_,i,j,k,m,x,y,w,v⟩ := p
  obtain ⟨h,g⟩ := tagsInside ht hu v (fun _ e => memberOrd o e) w.ord
  obtain ⟨p,q⟩ := tagsInside ht g w x.ord y.ord
  obtain ⟨a,b⟩ := tagsInside ht p x i.1.1 j.1.1
  obtain ⟨c,d⟩ := tagsInside ht q y k.1.1 m.1.1
  exact ⟨h,archiveInside ht a i,archiveInside ht b j,archiveInside ht c k,archiveInside ht d m⟩

end IU611.Martin
