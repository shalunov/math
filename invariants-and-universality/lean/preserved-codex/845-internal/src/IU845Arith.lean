import IU845Bijection
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {a b c d x y A B X Y w : M}
variable {α : Type} {u v r t : (α → M) → M}

theorem dAdd (hu : Atom u) (hv : Atom v) (hr : Atom r) (ht : Atom t) :
    D (fun g => Add (u g) (v g) (r g) (t g)) := by
  have h1 := atomLift (atomLift hv)
  have h2 := atomLift (atomLift hr)
  have h3 := atomLift (atomLift (atomLift ht))
  unfold Add Disjoint Union
  repeat' first
    | assumption | apply dEquinum | apply dMem | apply dAnd | apply dOr
    | apply dIff | apply dNot | apply dImp | apply dAll | apply dEx | apply atomVar

theorem Add.comm (h : Add w a b c) : Add w b a c := by
  obtain ⟨k,x,y,d,e,u,v⟩ := h
  exact ⟨k,y,x,fun i hy hx => d i hx hy,fun i => (e i).trans or_comm,v,u⟩

theorem Add.unique (h : Add w a b c) (Z : ZF M) (hw : Omega w)
    (h' : Add w a b d) : c = d := by
  obtain ⟨k,x,y,f,e,u,v⟩ := h
  obtain ⟨l,i,j,g,t,p,q⟩ := h'
  exact Z.finiteEq hw c k d l (((u.sym Z).comp Z p).split Z ((v.sym Z).comp Z q) f g e t)

theorem ZF.addEmpty (Z : ZF M) (aw : a ∈ₘ w) (z : EmptySet b) : Add w a b a :=
  ⟨aw,a,b,fun i _ => z i,fun i => ⟨Or.inl,fun h => h.resolve_right (z i)⟩,Z.eqc a,Z.eqc b⟩

theorem Add.up (h : Add w a b c) (Z : ZF M) (hw : Omega w)
    (s : Succ b B) (t : Succ c X) : Add w a B X := by
  obtain ⟨cw,x,y,d,e,u,v⟩ := h
  obtain ⟨p,hp⟩ := Z.pair b b
  obtain ⟨q,hq⟩ := Z.pair c c
  have pb (i) : i ∈ₘ p ↔ i = b := (hp i).trans or_self_iff
  have qc (i) : i ∈ₘ q ↔ i = c := (hq i).trans or_self_iff
  have eq : Equinum p q := by
    apply Z.bij p q (fun i _ => i = i)
    · by_formula
    · exact fun _ _ => ⟨c,(qc c).mpr rfl,rfl⟩
    · exact fun _ _ => ⟨b,(pb b).mpr rfl,rfl⟩
    · exact fun _ j k _ jh kh _ _ => ((qc j).mp jh).trans ((qc k).mp kh).symm
    · exact fun i j _ ih jh _ _ _ => ((pb i).mp ih).trans ((pb j).mp jh).symm
  obtain ⟨T,ht⟩ := Z.hasUnion y q
  have out (i) (ic : i ∈ₘ c) (iq : i ∈ₘ q) := Z.irrefl c ((qc i).mp iq ▸ ic)
  refine ⟨Z.succMem hw t cw,x,T,?_,?_,u,v.split Z eq ?_ ?_ ?_ ht⟩
  · exact fun i ix it => ((ht i).mp it).elim (d i ix) (out i ((e i).mpr (.inl ix)))
  · intro i
    rw [t i,e i,ht i,qc i,or_assoc]
  · exact fun i ib ip => Z.irrefl b ((pb i).mp ip ▸ ib)
  · exact fun i iy => out i ((e i).mpr (.inr iy))
  · exact fun i => (s i).trans (or_congr_right (pb i).symm)

theorem ZF.plus (Z : ZF M) (hw : Omega w) (aw : a ∈ₘ w) :
    ∀ b, b ∈ₘ w → ∃ c, Add w a b c := by
  apply Z.omegaInd hw (fun b => ∃ c, Add w a b c)
  · apply dEx
    exact dAdd (atomParam w) (atomParam a) (atomVar (.inl 0 : Fin 1 ⊕ Fin 1)) (atomVar (Sum.inr 0))
  · exact fun _ h => ⟨a,Z.addEmpty aw h⟩
  · rintro _ _ ⟨c,e⟩ _ s
    obtain ⟨_,t,_⟩ := hw.1.2 c e.1
    exact ⟨_,e.up Z hw s t⟩

theorem ZF.prod (Z : ZF M) (a b : M) : ∃ p, Product a b p := by
  obtain ⟨p,hp,all⟩ := Z.relation a b (fun i _ => i = i) (dEq (atomVar 0) (atomVar 0))
  refine ⟨p,fun i => ⟨hp i,?_⟩⟩
  rintro ⟨x,y,xa,yb,op⟩
  obtain ⟨j,h,op'⟩ := (all _ _ xa yb).mpr rfl
  exact Z.uniqueOP op' op ▸ h

theorem Mul.unique (h : Mul w a b c) (Z : ZF M) (hw : Omega w) (h' : Mul w a b d) :
    c = d := by
  obtain ⟨cw,p,hp,e⟩ := h
  obtain ⟨dw,q,hq,t⟩ := h'
  rw [Z.ext q p (fun i => (hq i).trans (hp i).symm)] at t
  exact Z.finiteEq hw c cw d dw ((e.sym Z).comp Z t)

theorem ZF.mulEmpty (Z : ZF M) (a : M) (bw : b ∈ₘ w) (e : EmptySet b) : Mul w a b b :=
  ⟨bw,b,fun i => ⟨fun h => (e i h).elim,fun ⟨_,j,_,jh,_⟩ => (e j jh).elim⟩,Z.eqc b⟩

theorem Mul.up (h : Mul w a b c) (Z : ZF M) (s : Succ b B)
    (e : Add w c a d) : Mul w a B d := by
  obtain ⟨_,p,hp,ep⟩ := h
  obtain ⟨dw,x,y,dis,u,ex,ey⟩ := e
  obtain ⟨q,hq⟩ := Z.prod a B
  obtain ⟨r,hr⟩ := Z.hasDiff q p
  have eq : ∀ i, i ∈ₘ r ↔ ∃ j, j ∈ₘ a ∧ OP j b i := by
    intro i
    rw [hr i,hq i,hp i]
    constructor
    · rintro ⟨⟨j,k,ja,kB,t⟩,n⟩
      rcases (s k).mp kB with kb|rfl
      · exact (n ⟨j,k,ja,kb,t⟩).elim
      · exact ⟨j,ja,t⟩
    · rintro ⟨j,ja,t⟩
      refine ⟨⟨j,b,ja,(s b).mpr (.inr rfl),t⟩,?_⟩
      rintro ⟨_,k,_,kb,t'⟩
      exact Z.irrefl b ((opInj t' t).2 ▸ kb)
  have ar : Equinum a r := by
    apply Z.bij a r (fun j i => OP j b i)
    · by_formula
    · intro j ja
      obtain ⟨i,t⟩ := Z.hasOP j b
      exact ⟨i,(eq i).mpr ⟨j,ja,t⟩,t⟩
    · exact fun i => (eq i).mp
    · exact fun _ _ _ _ _ _ => Z.uniqueOP
    · exact fun _ _ _ _ _ _ t t' => (opInj t t').1
  have uni : Union p r q := by
    intro i
    rw [hr i]
    refine ⟨fun iq => (Classical.em (i ∈ₘ p)).imp_right fun n => ⟨iq,n⟩,
      fun k => k.elim ?_ And.left⟩
    intro ip
    obtain ⟨j,k,ja,kb,t⟩ := (hp i).mp ip
    exact (hq i).mpr ⟨j,k,ja,(s k).mpr (.inl kb),t⟩
  exact ⟨dw,q,hq,(ep.comp Z ex).split Z ((ar.sym Z).comp Z ey)
    (fun i ip ir => ((hr i).mp ir).2 ip) dis uni u⟩

theorem ZF.times (Z : ZF M) (hw : Omega w) (aw : a ∈ₘ w) :
    ∀ b, b ∈ₘ w → ∃ c, Mul w a b c := by
  apply Z.omegaInd hw (fun b => ∃ c, Mul w a b c)
  · apply dEx
    exact dMul (atomParam w) (atomParam a) (atomVar (.inl 0 : Fin 1 ⊕ Fin 1)) (atomVar (Sum.inr 0))
  · intro z e
    obtain ⟨l,t,lw⟩ := hw.1.1
    exact ⟨z,Z.mulEmpty a (Z.emptyEq t e ▸ lw) e⟩
  · rintro _ _ ⟨c,t⟩ _ s
    obtain ⟨d,e⟩ := Z.plus hw t.1 _ aw
    exact ⟨d,t.up Z s e⟩
end IU845
