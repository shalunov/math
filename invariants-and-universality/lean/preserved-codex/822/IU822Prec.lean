import IU822JoinLe
namespace IU822Internal
open Oracle
universe u
variable {M : Type u} [L.Structure M]

def recPair (f g q : M) : Prop :=
  ∃ p y, orderedPair q p y ∧ precRun f g p y

def zeroPair (q : M) : Prop :=
  ∃ i y, orderedPair q i y ∧ nat i ∧ zero y

def stepTrace (a g t n : M) : Prop :=
  ∀ i, mem i n → ∃ j v w k l, succ i j ∧ app t i v ∧ app t j w ∧
       pairCode i v k ∧ pairCode a k l ∧ app g l w

def traceEqual (t u n i : M) : Prop :=
  (mem i n ∨ i = n) → ∀ x y, app t i x → app u i y → x = y

end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle

theorem drecPair (f g q : α) :
    Expressible (M := M) (fun valuation => recPair (valuation f) (valuation g) (valuation q)) :=
  dex (dex (dand (dorderedPair (.inl (.inl q)) (.inl (.inr ())) (.inr ())) (dprecRun (.inl (.inl f)) (.inl (.inl g)) (.inl (.inr ())) (.inr ()))))

theorem dzeroPair (q : α) :
    Expressible (M := M) (fun valuation => zeroPair (valuation q)) :=
  dex (dex (dand (dorderedPair (.inl (.inl q)) (.inl (.inr ())) (.inr ())) (dand (dnat (.inl (.inr ()))) (dzero (.inr ())))))

theorem dstepTrace (a g t n : α) :
    Expressible (M := M) (fun valuation => stepTrace (valuation a) (valuation g) (valuation t) (valuation n)) :=
  dall (dimp (dmem (.inr ()) (.inl n)) (dex (dex (dex (dex (dex (dand (dsucc (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl t)))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl t)))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ())))) (dand (dpairCode (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dpairCode (.inl (.inl (.inl (.inl (.inl (.inl a)))))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl (.inl (.inl (.inl g)))))) (.inr ()) (.inl (.inl (.inr ())))))))))))))))

theorem dtraceEqual (t u n i : α) :
    Expressible (M := M) (fun valuation => traceEqual (valuation t) (valuation u) (valuation n) (valuation i)) :=
  dimp (dor (dmem i n) (deq i n)) (dall (dall (dimp (dapp (.inl (.inl t)) (.inl (.inl i)) (.inl (.inr ()))) (dimp (dapp (.inl (.inl u)) (.inl (.inl i)) (.inr ())) (deq (.inl (.inr ())) (.inr ()))))))

end IU822Internal.Code

namespace IU822Internal.Oracle
open FirstOrder FirstOrder.Language Code
universe u
variable {M : Type u} [L.Structure M]

theorem trace_value_unique (h : M ⊨ zf) {g a n e t u w c x y : M}
    (pg : partialGraph g) (hn : nat n) (he : zero e) {d : M}
    (gd : graph t d w) (gu : graph u d w)
    (ct : app t e c) (cu : app u e c) (st : stepTrace a g t n) (su : stepTrace a g u n)
    (ht : app t n x) (hu : app u n y) : x = y := by
  have hd : (Set.univ : Set M).Definable₁ L {i | traceEqual t u n i} :=
    parameters (M := M) (n := 3) (k := 1)
      (dtraceEqual (α := Fin 3 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0)) ![t,u,n]
  have eq : traceEqual t u n n := by
    refine zf_induction h hd ?_ ?_ n hn
    · intro i hi _ b b' hb hb'
      have ei := zf_zero_unique h hi he
      subst i
      exact (app_unique gd hb ct).trans (app_unique gu cu hb')
    intro i j _ ih hs hj b b' hb hb'
    have hin : mem i n := hj.elim (fun m => hn.transitive h _ _ m hs.self)
      (fun eq => eq ▸ hs.self)
    obtain ⟨j₁,v,w₁,k,l,h₁,iv,jw,hk,hl,gl⟩ := st i hin
    obtain ⟨j₂,v',w₂,k',l',h₂,iv',jw',hk',hl',gl'⟩ := su i hin
    have ej := zf_succ_unique h hs h₁
    have ej' := zf_succ_unique h hs h₂
    subst j₁ j₂
    have ev := ih (Or.inl hin) v v' iv iv'
    subst v'
    have ek := hk.unique h hk'
    subst k'
    have el := hl.unique h hl'
    subst l'
    exact (app_unique gd hb jw).trans ((pg.2 l _ _ gl gl').trans (app_unique gu jw' hb'))
  exact eq (.inr rfl) x y ht hu

theorem precRun_unique (h : M ⊨ zf) {f g p x y : M}
    (pf : partialGraph f) (pg : partialGraph g)
    (hx : precRun f g p x) (hy : precRun f g p y) : x = y := by
  obtain ⟨a,n,e,w,d,t,b,hp,he,hw,hd,gt,fb,tb,tx,st⟩ := hx
  obtain ⟨a',n',e',w',d',u,b',hp',he',hw',hd',gu,fb',ub,uy,su⟩ := hy
  obtain ⟨rfl,rfl⟩ := hp.inj h hp'
  have ee := zf_zero_unique h he he'
  have ew := zf_omega_unique h hw hw'
  have ed := zf_succ_unique h hd hd'
  have eb := pf.2 _ _ _ fb fb'
  subst e' w' d' b'
  exact trace_value_unique (a := a) h pg hp.2.1 he gt gu tb ub st su tx uy

theorem prec_computed (h : M ⊨ zf) {u f g : M} (hf : recursiveIn f u)
    (hg : recursiveIn g u) (pf : partialGraph f) (pg : partialGraph g) :
    computes u (precRun f g) := by
  have hd : (Set.univ : Set M).Definable₁ L {p | recPair f g p} :=
    parameters (M := M) (n := 2) (k := 1)
      (drecPair (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inl 1) (.inr 0)) ![f,g]
  have ht : ∀ p y, precRun f g p y → nat p ∧ nat y := by
    rintro p y ⟨_,_,_,_,_,_,_,hp,_,hw,_,gt,_,_,hy,_⟩
    exact ⟨hp.2.2.1,(hw.mem_iff _).mp (app_typed gt hy).2⟩
  obtain ⟨k,pk,ek⟩ := make_graph h (precRun f g) hd ht (fun _ _ _ => precRun_unique h pf pg)
  have hk : combine f g k := Or.inr (Or.inr ⟨pk,fun i j _ _ => ek i j⟩)
  exact ⟨k,hk.recursiveIn pf pg hf hg,pk,ek⟩

end IU822Internal.Oracle
