import IU845Normalize
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {a b c d x y A B X Y w : M}

theorem ZF.bij (Z : ZF M) (a b : M) (R : M → M → Prop)
    (defi : D (fun v : Fin 2 → M => R (v 0) (v 1)))
    (tot : ∀ i, i ∈ₘ a → ∃ j, j ∈ₘ b ∧ R i j)
    (onto : ∀ j, j ∈ₘ b → ∃ i, i ∈ₘ a ∧ R i j)
    (uniq : ∀ i j k, i ∈ₘ a → j ∈ₘ b → k ∈ₘ b → R i j → R i k → j = k)
    (inj : ∀ i j k, i ∈ₘ a → j ∈ₘ a → k ∈ₘ b → R i k → R j k → i = j) :
    Equinum a b := by
  obtain ⟨f,hf,e⟩ := Z.relation a b R defi
  have pair {i j} (h : At f i j) : i ∈ₘ a ∧ j ∈ₘ b ∧ R i j := by
    obtain ⟨p,pf,op⟩ := h
    obtain ⟨i',j',ia,jb,op'⟩ := hf p pf
    obtain ⟨rfl,rfl⟩ := opInj op op'
    exact ⟨ia,jb,(e _ _ ia jb).mp ⟨p,pf,op⟩⟩
  refine ⟨f,⟨hf,?_⟩,?_,?_⟩
  · intro i ia
    obtain ⟨j,jb,r⟩ := tot i ia
    exact ⟨j,(e i j ia jb).mpr r,fun k h =>
      uniq i k j ia (pair h).2.1 jb (pair h).2.2 r⟩
  · intro i j k h g
    exact inj i j k (pair h).1 (pair g).1 (pair h).2.1 (pair h).2.2 (pair g).2.2
  · intro j jb
    obtain ⟨i,ia,r⟩ := onto j jb
    exact ⟨i,(e i j ia jb).mpr r⟩

theorem ZF.eqc (Z : ZF M) (a : M) : Equinum a a :=
  Z.bij a a Eq (dEq (atomVar 0) (atomVar 1))
    (fun i h => ⟨i,h,rfl⟩) (fun i h => ⟨i,h,rfl⟩)
    (fun _ _ _ _ _ _ h g => h.symm.trans g) (fun _ _ _ _ _ _ h g => h.trans g.symm)

theorem Equinum.sym (ab : Equinum a b) (Z : ZF M) : Equinum b a := by
  obtain ⟨f,h,i,o⟩ := ab
  exact Z.bij b a (fun x y => At f y x) (dAt (atomParam f) (atomVar 1) (atomVar 0))
    (fun x xb => by obtain ⟨y,e⟩ := o x xb; exact ⟨y,(Graph.pair h e).1,e⟩)
    (fun x xa => by obtain ⟨y,e⟩ := Graph.get h xa; exact ⟨y,(Graph.pair h e).2,e⟩)
    (fun _ _ _ _ _ _ => i _ _ _) (fun _ _ _ _ _ _ => Graph.uniq h)

theorem Equinum.comp (ab : Equinum a b) (Z : ZF M) (bc : Equinum b c) : Equinum a c := by
  obtain ⟨f,h,i,o⟩ := ab
  obtain ⟨g,k,j,p⟩ := bc
  apply Z.bij a c (fun x z => ∃ y, At f x y ∧ At g y z)
  · by_formula
  · intro x xa
    obtain ⟨y,xy⟩ := Graph.get h xa
    obtain ⟨z,yz⟩ := Graph.get k (Graph.pair h xy).2
    exact ⟨z,(Graph.pair k yz).2,y,xy,yz⟩
  · intro z zc
    obtain ⟨y,yz⟩ := p z zc
    obtain ⟨x,xy⟩ := o y (Graph.pair k yz).1
    exact ⟨x,(Graph.pair h xy).1,y,xy,yz⟩
  · rintro _ _ _ _ _ _ ⟨_,t,r⟩ ⟨_,u,s⟩
    exact Graph.uniq k (Graph.uniq h t u ▸ r) s
  · rintro _ _ _ _ _ _ ⟨_,t,r⟩ ⟨_,u,s⟩
    exact i _ _ _ (j _ _ _ r s ▸ t) u

theorem Equinum.split (ab : Equinum a b) (Z : ZF M) (xy : Equinum x y)
    (d : Disjoint a x) (e : Disjoint b y) (l : Union a x A) (r : Union b y B) :
    Equinum A B := by
  obtain ⟨f,h,i,o⟩ := ab
  obtain ⟨g,k,j,p⟩ := xy
  apply Z.bij A B (fun u v => At f u v ∨ At g u v)
  · by_formula
  · intro u hu
    rcases (l u).mp hu with ha|hx
    · obtain ⟨v,t⟩ := Graph.get h ha
      exact ⟨v,(r v).mpr (.inl (Graph.pair h t).2),.inl t⟩
    · obtain ⟨v,t⟩ := Graph.get k hx
      exact ⟨v,(r v).mpr (.inr (Graph.pair k t).2),.inr t⟩
  · intro v hv
    rcases (r v).mp hv with hb|hy
    · obtain ⟨u,t⟩ := o v hb
      exact ⟨u,(l u).mpr (.inl (Graph.pair h t).1),.inl t⟩
    · obtain ⟨u,t⟩ := p v hy
      exact ⟨u,(l u).mpr (.inr (Graph.pair k t).1),.inr t⟩
  · rintro u v t _ _ _ (s|s) (g'|g')
    · exact Graph.uniq h s g'
    · exact (d u (Graph.pair h s).1 (Graph.pair k g').1).elim
    · exact (d u (Graph.pair h g').1 (Graph.pair k s).1).elim
    · exact Graph.uniq k s g'
  · rintro u v t _ _ _ (s|s) (g'|g')
    · exact i _ _ _ s g'
    · exact (e t (Graph.pair h s).2 (Graph.pair k g').2).elim
    · exact (e t (Graph.pair h g').2 (Graph.pair k s).2).elim
    · exact j _ _ _ s g'

theorem ZF.irrefl (Z : ZF M) (a : M) : ¬ a ∈ₘ a := fun t => Z.noCycle t t

theorem Equinum.cancel (ab : Equinum A B) (Z : ZF M) (l : Succ a A)
    (r : Succ b B) : Equinum a b := by
  obtain ⟨f,h,i,o⟩ := ab
  obtain ⟨v,av⟩ := Graph.get h ((l a).mpr (.inr rfl))
  obtain ⟨u,ub⟩ := o b ((r b).mpr (.inr rfl))
  apply Z.bij a b (fun x y => At f x y ∨ (x = u ∧ y = v))
  · by_formula
  · intro x hx
    obtain ⟨y,xy⟩ := Graph.get h ((l x).mpr (.inl hx))
    rcases (r y).mp (Graph.pair h xy).2 with yb|ey
    · exact ⟨y,yb,.inl xy⟩
    subst y
    have xu := i _ _ _ xy ub
    refine ⟨v,((r v).mp (Graph.pair h av).2).resolve_right ?_,.inr ⟨xu,rfl⟩⟩
    intro e
    subst v
    exact Z.irrefl a (i _ _ _ xy av ▸ hx)
  · intro y hy
    obtain ⟨x,xy⟩ := o y ((r y).mpr (.inl hy))
    rcases (l x).mp (Graph.pair h xy).1 with xa|ex
    · exact ⟨x,xa,.inl xy⟩
    subst x
    have yv := Graph.uniq h xy av
    refine ⟨u,((l u).mp (Graph.pair h ub).1).resolve_right ?_,.inr ⟨rfl,yv⟩⟩
    intro e
    subst u
    exact Z.irrefl b (Graph.uniq h xy ub ▸ hy)
  · rintro x y t _ yb tb (s|⟨rfl,rfl⟩) (g|⟨e,d⟩)
    · exact Graph.uniq h s g
    · exact (Z.irrefl b (Graph.uniq h (e ▸ s) ub ▸ yb)).elim
    · exact (Z.irrefl b (Graph.uniq h g ub ▸ tb)).elim
    · exact d.symm
  · rintro x y t xa ya _ (s|⟨rfl,rfl⟩) (g|⟨e,d⟩)
    · exact i _ _ _ s g
    · subst t
      exact (Z.irrefl a (i _ _ _ s av ▸ xa)).elim
    · exact (Z.irrefl a (i _ _ _ g av ▸ ya)).elim
    · exact e.symm

theorem Equinum.empty (h : Equinum a b) (ha : EmptySet a) : EmptySet b := by
  obtain ⟨_,f,_,o⟩ := h
  intro y yb
  obtain ⟨x,t⟩ := o y yb
  exact ha x (Graph.pair f t).1

theorem ZF.finiteEq (Z : ZF M) (hw : Omega w) :
    ∀ a, a ∈ₘ w → ∀ b, b ∈ₘ w → Equinum a b → a = b := by
  apply Z.omegaInd hw (fun a => ∀ b, b ∈ₘ w → Equinum a b → a = b)
  · apply dAll
    apply dImp
    · by_formula
    apply dImp
    · exact dEquinum (atomVar (.inl 0 : Fin 1 ⊕ Fin 1)) (atomVar (Sum.inr 0))
    · by_formula
  · exact fun _ h _ _ e => Z.emptyEq h (e.empty h)
  · intro a _ ih A l b bw e
    rcases Z.prev hw b bw with z|⟨t,tw,r⟩
    · exact (((e.sym Z).empty z) a ((l a).mpr (.inr rfl))).elim
    have at' := ih t tw (e.cancel Z l r)
    subst t
    exact Z.succEq l r
end IU845
