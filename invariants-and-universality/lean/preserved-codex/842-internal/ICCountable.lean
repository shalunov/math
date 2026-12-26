import ICFold

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l m n f g p q t r s u v : V}
namespace ZF
variable (h : ZF z w)
include h

theorem foldRecover (gi : inj g (box w w) (N w)) (nn : N w n)
    (ff : seq w n f) (fq : seq w n q)
    (fa : fold z w g f n a) (qa : fold z w g q n a) : f = q := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨i,t,ni,st,_,ta,pt⟩ := fa
  obtain ⟨j,u,nj,su,_,ua,pu⟩ := qa
  have ij := h.uniqueSucc ni nj
  subst j
  let P := fun m => e m i → ∀ v, G t m v → G u m v →
    ∀ k c, e k m → G f k c → G q k c
  have inducts := h.induct P (by fm)
    (fun _ _ _ _ _ _ kz => (h.empty _ kz).elim) (by
      intro m k _ mk ih ki v tv uv l b lk lb
      have mi := (mk _).mpr (.inr rfl)
      have mn : e m n := by
        rcases (ni _).mp ki with kn|rfl
        · exact h.transNat nn k kn m mi
        · exact mi
      have ei := (ni _).mpr (.inl mn)
      obtain ⟨x,mx⟩ := fn.val st ei
      obtain ⟨y,my⟩ := fn.val su ei
      obtain ⟨c,mc⟩ := fn.val ff mn
      obtain ⟨d,md⟩ := fn.val fq mn
      obtain ⟨xy,cd⟩ := linkInjective gi (pt m k x c v mn mk mx mc tv)
        (pu m k y d v mn mk my md uv)
      subst y
      subst d
      rcases (mk _).mp lk with lm|rfl
      · exact ih ei _ mx my _ _ lm lb
      · exact fn.unique ff mc lb mn ▸ md)
  exact h.fnExt ff fq fun k c kc => inducts n nn ((ni _).mpr (.inr rfl)) a ta ua
    k c (fn.typed ff kc).1 kc

theorem codeHistExists (gi : inj g (box w w) (N w)) (hf : hist w f) :
    ∃! p, histCode z w g f p := by
  obtain ⟨n,nn,ff⟩ := hf
  obtain ⟨r,fr⟩ := h.foldExists gi nn ff
  obtain ⟨_,_,_,st,_,tr,_⟩ := id fr
  obtain ⟨p,np⟩ := h.linkExists gi nn (fn.typed st tr).2
  refine ⟨p,⟨n,r,nn,ff,fr,np⟩,?_⟩
  rintro q ⟨m,s,_,fm',fs,mq⟩
  have eq := h.seqLen ff fm'
  subst m
  rw [h.foldUnique gi nn ff fs fr] at mq
  exact h.linkUnique gi mq np

theorem countableHistory : ∃ f, inj f (hist w) (N w) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,gi,_⟩ := h.opNatPair
  obtain ⟨f,ff,pf⟩ := h.assignOn h.historySet (histCode z w g) (by fm) (N w)
    (fun _ hf => h.codeHistExists gi hf)
    (fun _ _ _ ⟨_,_,_,_,_,lp⟩ => linkNat gi lp)
  refine ⟨f,ff,?_⟩
  intro a b p ap bp
  obtain ⟨n,r,nn,na,ar,lp⟩ := ((pf _ _).mp ap).2
  obtain ⟨m,s,_,mb,bs,lq⟩ := ((pf _ _).mp bp).2
  obtain ⟨nm,rs⟩ := linkInjective gi lp lq
  subst m
  subst s
  exact h.foldRecover gi nn na mb ar bs

theorem countableTree : ∃ f, inj f (fun p => ∃ n a, N w n ∧ sub a n ∧ op n a p) (N w) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨C,hC⟩ := h.pow w
  let T := fun p => ∃ n a, N w n ∧ sub a n ∧ op n a p
  have nt : named T := by
    obtain ⟨B,hB⟩ := h.product w C
    obtain ⟨U,hU⟩ := h.sep B T (by fm)
    refine ⟨U,fun p => (hU p).trans (and_iff_right_of_imp ?_)⟩
    rintro ⟨n,a,nn,an,o⟩
    exact (hB _).mpr ⟨n,a,nn,(hC _).mpr (an.trans (h.natSub nn)),o⟩
  obtain ⟨j,nj,sj⟩ := h.next h.zero
  have ne := h.neZero ((sj _).mpr (.inr rfl))
  let P := fun p f => ∃ n a, op n a p ∧ seq w n f ∧
    ∀ i b, G f i b → (e i a ∧ b = j) ∨ (¬ e i a ∧ b = z)
  obtain ⟨f,ff,pf⟩ := h.assignOn nt P (by fm) (hist w) (by
    rintro p ⟨n,a,nn,an,o⟩
    obtain ⟨g,fg,pg⟩ := h.graph n w (fun i b => (e i a ∧ b = j) ∨ (¬e i a ∧ b = z))
      (by fm) (by
        intro i _
        by_cases ia : e i a
        · exact ⟨j,⟨nj,.inl ⟨ia,rfl⟩⟩,fun _ b => (b.2.resolve_right fun t => t.1 ia).2⟩
        · exact ⟨z,⟨h.zero,.inr ⟨ia,rfl⟩⟩,fun _ b => (b.2.resolve_left fun t => ia t.1).2⟩)
    refine ⟨g,⟨n,a,o,fg,fun _ _ r => ((pg _ _).mp r).2.2⟩,?_⟩
    rintro t ⟨m,b,ob,ft,pt⟩
    obtain ⟨eq,ab⟩ := opUnique ob o
    subst m
    subst b
    exact h.fnExt ft fg (fun i d id => (pg _ _).mpr ⟨(fn.typed ft id).1,
      (fn.typed ft id).2,pt _ _ id⟩)) (by
    rintro p g ⟨n,a,nn,_,o⟩ ⟨m,b,ob,fg,_⟩
    exact ⟨m,(opUnique o ob).1 ▸ nn,fg⟩)
  have decode {p v : V} (pv : G f p v) : ∃ n a, op n a p ∧ seq w n v ∧ bits z v a := by
    obtain ⟨⟨n,a,_,an,o⟩,⟨m,b,ob,fv,pt⟩⟩ := (pf _ _).mp pv
    obtain ⟨eq,ab⟩ := opUnique ob o
    subst m
    subst b
    refine ⟨n,a,o,fv,?_⟩
    intro i
    constructor
    · intro ia
      obtain ⟨b,ib⟩ := fn.val fv (an i ia)
      exact ⟨b,ib,fun bz => ne (((pt _ _ ib).resolve_right fun t => t.1 ia).2.symm.trans bz)⟩
    · rintro ⟨b,ib,bz⟩
      exact ((pt _ _ ib).resolve_right fun t => bz t.2).1
  have fi : inj f T (hist w) := by
    refine ⟨ff,?_⟩
    intro p q v pv qv
    obtain ⟨n,a,o,fv,ba⟩ := decode pv
    obtain ⟨m,b,ob,gv,bb⟩ := decode qv
    rw [h.seqLen gv fv,h.bitsUnique bb ba] at ob
    exact h.opSingle o ob
  obtain ⟨g,gi⟩ := h.countableHistory
  obtain ⟨u,iu,_⟩ := h.composeInj nt fi gi
  exact ⟨u,iu⟩

end ZF
end IU842
