import NeemanDomain
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F T R L D f g u a b p q S U K B : M.obj}

/-- Product and intersection on the actual unary and binary tables.
The last two laws are the two rectangular slices of Definition 1.2(4a). -/
structure Rectangles (M : ZFCModel.{0}) (Q κ E F : M.obj) : Prop where
  single : ∀ S A B, M.atPair F S A → M.atPair F S B → A = B
  unary : ∀ d, M.mem d Q → M.sub d κ → ∃ A, M.atPair E d A
  binary : ∀ f g S, M.mem f Q → M.mem g Q → ShortBinaryTest M f g S false →
    ∀ I, M.Product κ κ I → M.sub S I → ∃ C, M.atPair F S C
  left : ∀ d A S C, M.atPair E d A → M.atPair F S C →
    (∀ i j, M.mem (M.ordered i j) S → M.mem i d) →
    ∀ i j, M.mem (M.ordered i j) C → M.mem i A
  right : ∀ d A S C T B, M.atPair E d A → M.atPair F S C → M.atPair F T B →
    (∀ i j, M.mem (M.ordered i j) T ↔ M.mem (M.ordered i j) S ∧ M.mem j d) →
    ∀ i j, M.mem (M.ordered i j) B ↔ M.mem (M.ordered i j) C ∧ M.mem j A

def LowTerms (M : ZFCModel.{0}) (Q κ L Λ E U : M.obj) :=
  ∀ p, M.mem p U ↔ ShortRepresentative M κ L Q E Λ p

theorem low_terms (M : ZFCModel.{0}) (Q κ L Λ E : M.obj) :
    ∃ U, LowTerms M Q κ L Λ E U := by
  obtain ⟨P,p⟩ := M.cartesian Q Λ
  obtain ⟨U,u⟩ := M.cut P (push κ (push L (push Q (push E (M.env Λ)))))
    (fun v => ShortRepresentative M (v 1) (v 2) (v 3) (v 4) (v 5) (v 0))
    (by unfold ShortRepresentative PartialFunctionOn LevyGraph; sets16410)
  change ∀ z, M.mem z U ↔ M.mem z P ∧ ShortRepresentative M κ L Q E Λ z at u
  refine ⟨U,fun z => (u _).trans ⟨And.right,?_⟩⟩
  rintro ⟨f,a,D,B,h,k,l,m,n,e⟩
  exact ⟨(p _).mpr ⟨_,_,h,k,e⟩,f,a,D,B,h,k,l,m,n,e⟩

theorem low_sub (t : Terms M Q κ Λ E T) (w : LowTerms M Q κ L Λ E U)
    (s : M.sub L Q) : M.sub U T := by
  intro p pu
  obtain ⟨f,a,D,B,h,k,l,m,n,e⟩ := (w _).mp pu
  have mf := l.2.map
  exact (t _).mpr ⟨_,_,_,_,h,k,⟨l.1,LevyGraph.of_map ⟨mf.1,fun _ i =>
    ⟨s _ (mf.2 _ i).1,(mf.2 _ i).2⟩⟩⟩,m,n,e⟩

private theorem decoded {i j : M.obj} (t : ShortBinaryTest M f g S false) :
    M.mem (M.ordered i j) S ↔ ∃ x y, M.atPair f i x ∧ M.atPair g j y ∧ M.mem x y := by
  rw [t]
  constructor
  · rintro ⟨_,_,_,_,u,v,z,m⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) z
    exact ⟨_,_,u,v,m⟩
  rintro ⟨_,_,u,v,m⟩
  exact ⟨_,_,_,_,u,v,rfl,m⟩

private theorem test_read {C : M.obj} (t : ShortBinaryTest M f g S false)
    (u : M.atPair F S C) (h : Rectangles M Q κ E F) :
    ShortExtenderRead M F (M.ordered f a) (M.ordered g b) false ↔ M.mem (M.ordered a b) C := by
  constructor
  · rintro ⟨_,_,_,_,S',C',e,v,t',u',p⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
    have same : S' = S := M.laws.ext _ _ (fun i => (t' _).trans (t _).symm)
    subst S'
    exact h.single _ _ _ u' u ▸ p
  exact fun p => ⟨_,_,_,_,_,_,rfl,rfl,t,u,p⟩

theorem trim_test (h : Rectangles M Q κ E F) (lq : M.sub L Q)
    (v : M.mem f Q) (w : M.mem g Q) (k : M.mem u Q)
    (pf : PartialFunctionOn M κ Q f D)
    {J d A : M.obj} (pu : PartialFunctionOn M κ Q u J)
    (pg : PartialFunctionOn M κ L g d) (su : M.sub g f)
    (im : M.atPair E d A) (aA : M.mem a A) :
    ShortExtenderRead M F (M.ordered u b) (M.ordered f a) false ↔
    ShortExtenderRead M F (M.ordered u b) (M.ordered g a) false := by
  obtain ⟨I,i⟩ := M.cartesian κ κ
  obtain ⟨S,si,s⟩ := actual_short_binary_test i pu pf false
  have mg := pg.2.map
  have pq : PartialFunctionOn M κ Q g d := ⟨pg.1,LevyGraph.of_map ⟨mg.1,fun _ a =>
    ⟨lq _ (mg.2 _ a).1,(mg.2 _ a).2⟩⟩⟩
  obtain ⟨T',ti,t⟩ := actual_short_binary_test i pu pq false
  obtain ⟨C,c⟩ := h.binary _ _ _ k v s _ i si
  obtain ⟨B',z⟩ := h.binary _ _ _ k w t _ i ti
  have eq (l r : M.obj) :
      M.mem (M.ordered l r) T' ↔ M.mem (M.ordered l r) S ∧ M.mem r d := by
    rw [decoded t,decoded s]
    constructor
    · rintro ⟨x,y,a',b',m⟩
      exact ⟨⟨x,y,a',su _ b',m⟩,(pair_domain pg.2.map b').1⟩
    rintro ⟨⟨x,y,p,q,m⟩,rd⟩
    have q' := (pg.2.map.2 _ rd).2
    have e := (map_at pf.2.map (su _ q')).symm.trans (map_at pf.2.map q)
    exact ⟨x,y,p,e ▸ q',m⟩
  rw [test_read s c h,test_read t z h,h.right _ _ _ _ _ _ im c z eq,and_iff_left aA]

theorem trim_representative (t : Terms M Q κ Λ E T) (w : LowTerms M Q κ L Λ E U)
    (h : Rectangles M Q κ E F) (l : Local M Q) (k : M.mem κ Q) (b : M.mem L Q)
    (tr : M.isTrans L) (r : M.Rel T T R (fun p q => ShortExtenderRead M F p q false))
    (pu : M.mem p U) (qt : M.mem q T) (qp : M.atPair R q p) :
    ∃ v, M.mem v U ∧ M.atPair R v p ∧
      ∀ u, M.mem u T → (M.atPair R u q ↔ M.atPair R u v) := by
  have sub := low_sub t w (l.trans _ b)
  have read := (r.2 _ _ qt (sub _ pu)).mp qp
  obtain ⟨f,a,D,_,fq,al,pf,_,_,rfl⟩ := (t _).mp qt
  obtain ⟨g,c,J,_,gq,cl,pg,_,_,rfl⟩ := (w _).mp pu
  obtain ⟨d,f',dx,f'x,pf',sf,spec⟩ := l.trim k b fq pf
  obtain ⟨A,ea⟩ := h.unary _ dx pf'.1
  obtain ⟨_,_,_,_,S,C,z,z',s,fc,hit⟩ := read
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) z
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) z'
  have ad : M.mem a A := by
    refine h.left _ _ _ _ ea fc ?_ _ _ hit
    intro i j ij
    obtain ⟨x,y,u,v,m⟩ := (decoded s).mp ij
    have a' := (spec _ _).mpr ⟨u,tr _ (pair_domain pg.2.map v).2 _ m⟩
    exact (pair_domain pf'.2.map a').1
  have low : M.mem (M.ordered f' a) U := (w _).mpr ⟨_,_,_,_,f'x,al,pf',ea,ad,rfl⟩
  refine ⟨_,low,(r.2 _ _ (sub _ low) (sub _ pu)).mpr ?_,?_⟩
  · refine ⟨_,_,_,_,S,C,rfl,rfl,?_,fc,hit⟩
    intro y
    rw [s]
    constructor
    · rintro ⟨i,j,x,z,u,v,e,m⟩
      exact ⟨_,_,_,_,(spec _ _).mpr ⟨u,tr _ (pair_domain pg.2.map v).2 _ m⟩,v,e,m⟩
    rintro ⟨i,j,x,z,u,v,e,m⟩
    exact ⟨_,_,_,_,sf _ u,v,e,m⟩
  intro y yt
  obtain ⟨u,β,_,_,uq,_,us,_,_,rfl⟩ := (t _).mp yt
  rw [r.2 _ _ yt qt,r.2 _ _ yt (sub _ low)]
  exact trim_test h (l.trans _ b) fq f'x uq pf us pf' sf ea ad

end IU13B1.Neeman
