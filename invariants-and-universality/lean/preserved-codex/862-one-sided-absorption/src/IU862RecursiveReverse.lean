import IU862RecursiveNative
import IU862PartialPair

open IU16410 IU823FO IU882 Classical IU862.Native.Iteration IU862.Native.Arithmetic
open FirstOrder FirstOrder.Language IU822Internal IU822Internal.Oracle
noncomputable section
namespace IU862.Native.Bridge.Recursive
universe u
variable {M : IU823FO.Model.{u}} {o : Fn M} {f g k : Fn M}
set_option maxHeartbeats 4500000
set_option maxRecDepth 5200

open IU823FO.Computes

theorem sqCalc (a : Computes o f) (b : Computes o g) :
    Computes o (fun i => square (f i) (g i)) :=
  Partial.computes_pair a b

theorem eqCalc (a : Computes o f) (b : Computes o g) (c : Computes o k) {l : Fn M}
    (d : Computes o l) : Computes o (fun i => if f i = g i then k i else l i) := by
  apply (a.iflt b d (b.iflt a d c)).cong
  intro i
  split
  next h => exact (ite_eq_right (ne_of_lt h)).symm
  next h =>
    have e := (total _ _).resolve_right h
    rcases e with e|e
    · rw [e,ite_eq_right (ir _),ite_eq_left rfl]
    · rw [ite_eq_left e,ite_eq_right (Ne.symm (ne_of_lt e))]

/-- A successful output of a partial graph is signalled by its successor.
Every finite stage reports either no answer or that correct answer.
Beyond an internal bound it reports the answer at every stage. -/
def Tracks (v : Fn M) (y : N M) :=
  (∀ b, v b = 0 ∨ v b = S y) ∧ ∃ r, ∀ b, r ≤ b → v b = S y

def traceAt (f : Fn M) (x y : N M) := Tracks (fun b => f (cp x b)) y

def Covered (o : Fn M) (F : M.obj) :=
  ∃ f, Computes o f ∧ ∀ x y : N M, app F x.v y.v → traceAt f x y

theorem tracks_const (x : N M) : Tracks (fun _ => S x) x :=
  ⟨fun _ => .inr rfl,0,fun _ _ => rfl⟩

theorem Tracks.transfer {x y : N M} (a : Tracks f x) (b : Tracks g y)
    (p : ∀ t, f t = 0 → k t = 0)
    (q : ∀ t, f t = S x → k t = g t) : Tracks k y := by
  obtain ⟨r,u⟩ := a.2
  obtain ⟨s,v⟩ := b.2
  constructor
  · intro t
    rcases a.1 t with e|e
    · exact .inl (p t e)
    · rw [q t e]
      exact b.1 _
  · exact ⟨plus r s,fun t h => (q t (u t (ll (leP _ _) h))).trans (v t (ll (leQ _ _) h))⟩

theorem Tracks.congr {x : N M} (a : Tracks f x) (e : ∀ b, f b = g b) :
    Tracks g x := funext e ▸ a

theorem dTracks {Γ : Type u} {A : Ctx M Γ} {v : Γ → Fn M} {y : Γ → N M}
    (d : FnV A v) (h : Num A y) : D A (fun t => Tracks (v t) (y t)) := by
  unfold Tracks
  apply D.and
  · apply D.allN
    have e := d.up.call (Num.norm (V.last _))
    exact (e.eq (Num.const 0)).or (e.eq h.up.s)
  · apply D.exN
    apply D.allN
    let b := Num.norm (V.last A.up)
    exact ((Num.norm (V.last A)).up.le b).imp ((d.up.up.call b).eq h.up.up.s)

theorem dCovered (ho : Inside o) : D (base M) (Covered o) := by
  refine D.congr (p:=fun F => ∃ G, Computes o (val M G) ∧
    ∀ x y : N M, M.mem (M.ordered x.v y.v) F → traceAt (val M G) x y) ?_ ?_
  · apply D.ex
    let F := (V.root M).up
    let G := V.last (base M)
    refine (D.comp (FnV.fixed ho) (FnV.rd G)).and ?_
    apply D.allN
    apply D.allN
    let x := (Num.norm (V.last (base M).up)).up
    let y := Num.norm (V.last (base M).up.up)
    apply D.imp ((x.v.ord y.v).mem F.up.up)
    apply dTracks _ y
    exact Num.val G.up.up.up (x.up.cp (Num.norm (V.last _)))
  · intro F
    simp only [Covered,app_iff]
    exact ⟨fun ⟨_,h,e⟩ => ⟨_,h,e⟩,fun ⟨_,h,e⟩ =>
      ⟨_,by rw [h.1.graph.fun_eq]; exact h,by rw [h.1.graph.fun_eq]; exact e⟩⟩

theorem liftCoverage {F : M.obj} (d : Computes o f)
    (h : ∀ i j : N M, app F i.v j.v → f i = j) : Covered o F := by
  refine ⟨(fun i => S (f (lo i))),(d.ap ident.left).succ,fun x y hxy => ?_⟩
  apply (tracks_const y).congr
  intro b
  simp only [lo_cp,h _ _ hxy]

theorem nat_witness {x : M.obj} (a : nat x) : ∃ n : N M, x = n.v :=
  ⟨⟨_,nat_iff.mp a⟩,rfl⟩

variable [hz : M.obj ⊨ zf]
include hz

theorem invCalc : Computes o (fun i : N M => cp (fst i) (snd i)) := by
  let test := fun t : N M => if square (lo (hi t)) (hi (hi t)) = lo t then 0 else (1 : N M)
  have d : Computes o test :=
    eqCalc (sqCalc ident.right.left ident.right.right) ident.left (kon _) (kon _)
  apply d.search
  intro i
  obtain ⟨a,b,rfl⟩ := square_surj i
  rw [fst_square,snd_square]
  constructor
  · simp only [test,lo_cp,hi_cp,ite_true]
  · intro j hj
    simp only [test,lo_cp,hi_cp]
    split
    next e =>
      obtain ⟨c,d⟩ := square_inj e
      exact (ne_of_lt hj (by rw [← c,← d,split_all])).elim
    · exact nz

theorem basic_covered {G : M.obj} (b : basic G) : Covered o G := by
  rcases b with b|b|b|b
  · refine liftCoverage (kon 0) ?_
    exact fun i j h => (N.ext (zero_iff.mp ((b.2 _ _ (num i) (num j)).mp h))).symm
  · refine liftCoverage ident.succ ?_
    exact fun i j h => (N.ext (succ_iff.mp ((b.2 _ _ (num i) (num j)).mp h))).symm
  · refine liftCoverage (invCalc (o:=o)).left ?_
    intro i j h
    obtain ⟨a,p⟩ := (b.2 _ _ (num i) (num j)).mp h
    obtain ⟨k,rfl⟩ := nat_witness p.2.1
    obtain rfl := N.ext (p.unique hz (square_code j k))
    rw [fst_square,lo_cp]
  · refine liftCoverage (invCalc (o:=o)).right ?_
    intro i j h
    obtain ⟨a,p⟩ := (b.2 _ _ (num i) (num j)).mp h
    obtain ⟨k,rfl⟩ := nat_witness p.1
    obtain rfl := N.ext (p.unique hz (square_code k j))
    rw [snd_square,hi_cp]

omit hz in
theorem recStep {s : N M → N M → N M → N M}
    (d : Computes o (fun i => s (lo i) (lo (hi i)) (hi (hi i))))
    (x : N M) : Step (s x) := by
  intro Γ A i j a b
  have v := (FnV.fixed d.1).call ((Num.const x).cp (a.cp b))
  simpa only [lo_cp,hi_cp] using v

omit hz in
theorem iterNum {s : N M → N M → N M → N M}
    (d : Computes o (fun i => s (lo i) (lo (hi i)) (hi (hi i))))
    {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
    (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A (fun t => iter (i t) (s (j t)) (k t)) := by
  apply Num.iter (s:=fun t => s (j t)) a c
  have v := (FnV.fixed d.1).call (b.up.up.cp
    ((Num.norm (V.last A)).up.cp (Num.norm (V.last A.up))))
  simpa only [lo_cp,hi_cp] using v

theorem rec_covered {F G K : M.obj} (a : Covered o F) (b : Covered o G)
    (e : realizes K (precRun F G)) : Covered o K := by
  obtain ⟨f,hf,p⟩ := a
  obtain ⟨g,hg,q⟩ := b
  let s := fun r j v : N M =>
    if v = 0 then 0 else g (cp (square (lo r) (square j (pred v))) (hi r))
  have ds : Computes o (fun i => s (lo i) (lo (hi i)) (hi (hi i))) :=
    ident.right.right.ifz (kon _) (hg.ap ((sqCalc ident.left.left
      (sqCalc ident.right.left ident.right.right.prev)).pair ident.left.right))
  let r := fun t : N M => cp (fst (lo t)) (hi t)
  have dr : Computes o r := (((invCalc (o:=o)).ap ident.left).left.cong (b:=fun i => fst (lo i)) (fun _ => lo_cp _ _)).pair ident.right
  let len := fun t : N M => snd (lo t)
  have dl : Computes o len := ((invCalc (o:=o)).ap ident.left).right.cong (fun _ => hi_cp _ _)
  let step := fun t => s (r t)
  have valStep : Computes o (fun i => step (lo i) (lo (hi i)) (hi (hi i))) :=
    ds.ap ((dr.ap ident.left).pair ident.right) |>.cong (fun i => by
      simp only [step,lo_cp,hi_cp])
  refine ⟨_,loop (s:=step) dl (hf.ap dr) valStep,?_⟩
  intro x y h
  obtain ⟨a,n,z,w,l,t,v,pair,z0,hw,hl,gt,fv,tv,ty,ne⟩ :=
    (e.2 _ _ (num x) (num y)).mp h
  obtain ⟨i,rfl⟩ := nat_witness pair.1
  obtain ⟨m,rfl⟩ := nat_witness pair.2.1
  obtain rfl := N.ext (pair.unique hz (square_code i m))
  obtain rfl := zero_iff.mp z0
  obtain rfl := omega_iff.mp hw
  obtain rfl := succ_iff.mp hl
  have gt' := graph_iff.mp gt
  let run := fun j b => iter (f (cp i b)) (s (cp i b)) j
  have tr (j : N M) (l : j ≤ m) : Tracks (run j) (val M t j) := by
    apply D.ind (r:=fun j => j ≤ m → Tracks (run j) (val M t j)) _ _ _ j l
    · let x := Num.norm (V.root M)
      apply D.imp (x.le (Num.const m))
      apply dTracks _ (Num.val (V.const _) x)
      let r' := (Num.const i).cp (Num.norm (V.last (base M)))
      exact iterNum (s:=s) ds ((FnV.fixed hf.1).call r') r' x.up
    · intro _
      obtain rfl := (app_val gt' (i:=0) (ltS.mpr (zle m))).mp tv
      apply (p i _ fv).congr
      intro b
      exact (iter_zero _ (recStep (s:=s) ds _)).symm
    · intro j ih hj
      have lt := Sle.mp hj
      obtain ⟨l,u,v,k,w,hl,tu,tv,pk,pw,old⟩ := ne _ lt
      obtain rfl := succ_iff.mp hl
      obtain rfl := (app_val gt' (i:=j) (ltS.mpr (.inr lt))).mp tu
      obtain rfl := (app_val gt' (i:=S j) (ltS.mpr hj)).mp tv
      have ek := pk.unique hz (square_code j (val M t j))
      subst k
      have ew := pw.unique hz (square_code i _)
      subst w
      apply (ih (.inr lt)).transfer (q _ _ old)
      · intro b vb
        change iter _ _ (S j) = 0
        rw [iter_succ _ (recStep (s:=s) ds _)]
        exact ite_eq_left vb
      · intro b vb
        change iter _ _ (S j) = _
        rw [iter_succ _ (recStep (s:=s) ds _)]
        change run j b = _ at vb
        change s _ _ (run j b) = _
        simp only [s,vb,lo_cp,hi_cp,ite_eq_right (sn _),pred_s]
  have eq := N.ext ((app_val gt' (i:=m) (IU823FO.next m)).mp ty)
  rw [eq]
  apply (tr m (refl _)).congr
  intro b
  simp only [run,step,r,len,lo_cp,hi_cp,fst_square,snd_square]

theorem min_covered {F K : M.obj} (a : Covered o F)
    (e : realizes K (searchRun F)) : Covered o K := by
  obtain ⟨f,hf,p⟩ := a
  let s := fun r j v : N M =>
    let t := f (cp (square (lo r) j) (hi r))
    if v = 1 then (if t = 0 then 0 else if pred t = 0 then S (S j) else 1) else v
  have ds : Computes o (fun i => s (lo i) (lo (hi i)) (hi (hi i))) := by
    have dt := hf.ap ((sqCalc ident.left.left ident.right.left).pair ident.left.right)
    exact eqCalc ident.right.right (kon 1)
      (dt.ifz (kon _) (dt.prev.ifz ident.right.left.succ.succ (kon _))) ident.right.right
  have calcStep := loop (s:=s) ident.right.succ (kon 1) ds
  refine ⟨_,calcStep.prev,?_⟩
  intro x y h
  obtain ⟨len,w,t,z,hl,hw,gt,hz',atY,allT,noneT⟩ := (e.2 _ _ (num x) (num y)).mp h
  obtain rfl := succ_iff.mp hl
  obtain rfl := omega_iff.mp hw
  obtain rfl := zero_iff.mp hz'
  let run := fun j b => iter 1 (s (cp x b)) j
  have succR (j b : N M) : run (S j) b = s (cp x b) j (run j b) :=
    iter_succ _ (recStep (s:=s) ds _) _
  have step (j : N M) (hj : j ≤ y) (old : Tracks (run j) 0) :
      Tracks (run (S j)) (if j = y then S j else 0) := by
    obtain ⟨k,v,code,atF,atT⟩ := allT j.v (ltS.mpr hj)
    have ek := code.unique hz (square_code x j)
    subst k
    obtain ⟨n,rfl⟩ := nat_witness (nat_iff.mpr (app_typed gt atT).2)
    have test := p (square x j) n atF
    have val : (if n = 0 then S (S j) else (1 : N M)) =
        S (if j = y then S j else 0) := by
      rcases hj with rfl|lt
      · have en : n = 0 := N.ext (app_unique gt atT atY)
        rw [en,ite_eq_left rfl,ite_eq_left rfl]
      · have en : n ≠ 0 := fun en => noneT _ lt (by rw [en] at atT; exact atT)
        rw [ite_eq_right en,ite_eq_right (ne_of_lt lt)]
        rfl
    have ev (b : N M) (hb : run j b = 1) (hd : f (cp (square x j) b) = S n) :
        run (S j) b = S (if j = y then S j else 0) := by
      simp only [succR,s,hb,lo_cp,hi_cp,hd,ite_true,ite_eq_right (sn _),pred_s]
      exact val
    constructor
    · intro b
      rcases old.1 b with e|e
      · exact .inl (by rw [succR,e]; exact ite_eq_right nz.symm)
      rcases test.1 b with v|v
      · left
        change run j b = 1 at e
        simp only [succR,s,e,lo_cp,hi_cp,v,ite_true]
      exact .inr (ev b e v)
    · obtain ⟨l,u⟩ := old.2
      obtain ⟨r,v⟩ := test.2
      exact ⟨plus l r,fun b h => ev b (u b (ll (leP _ _) h)) (v b (ll (leQ _ _) h))⟩
  have pre (j : N M) (hj : j ≤ y) : Tracks (run j) 0 := by
    apply D.ind (r:=fun j => j ≤ y → Tracks (run j) 0) _ _ _ j hj
    · let i := Num.norm (V.root M)
      apply D.imp (i.le (Num.const y))
      apply dTracks _ (Num.const 0)
      exact iterNum (s:=s) ds (Num.const 1)
        ((Num.const x).cp (Num.norm (V.last (base M)))) i.up
    · intro _
      exact (tracks_const 0).congr (fun b => (iter_zero 1 (recStep (s:=s) ds (cp x b))).symm)
    · intro i ih l
      have lt := Sle.mp l
      have v := step i (.inr lt) (ih (.inr lt))
      rwa [ite_eq_right (ne_of_lt lt)] at v
  have hit := step y (refl y) (pre y (refl y))
  rw [ite_eq_left rfl] at hit
  have fixed (b i : N M) (l : y ≤ i) : run (S i) b = run (S y) b := by
    apply D.ind (r:=fun i => y ≤ i → run (S i) b = run (S y) b) _ _ _ i l
    · let j := Num.norm (V.root M)
      exact ((Num.const y).le j).imp
        ((iterNum (s:=s) ds (Num.const 1) (Num.const (cp x b)) j.s).eq (Num.const _))
    · intro le
      rw [anti le (zle _)]
    · intro j ih le
      rcases le with rfl|lt
      · rfl
      rw [succR (S j),ih (ltS.mp lt)]
      rcases hit.1 b with e|e
      · rw [e]; exact ite_eq_right nz.symm
      · rw [e]; exact ite_eq_right (fun t => sn y (injS t))
  unfold traceAt
  simp only [hi_cp]
  change Tracks (fun b => pred (run (S b) b)) y
  constructor
  · intro b
    dsimp only
    rcases total y b with h|h
    · rw [fixed b _ h]
      rcases hit.1 b with e|e
      · exact .inl (by rw [e,pred0])
      · exact .inr (by rw [e,pred_s])
    · left
      rcases (pre (S b) (Sle.mpr h)).1 b with e|e
      · rw [e,pred0]
      · rw [e,pred_s]
  · obtain ⟨r,v⟩ := hit.2
    refine ⟨plus r y,fun b hb => ?_⟩
    dsimp only
    rw [fixed b _ (ll (leQ _ _) hb),v b (ll (leP _ _) hb),pred_s]

theorem combined_covered {F G K : M.obj} (a : Covered o F) (b : Covered o G)
    (pg' : partialGraph G) (e : combine F G K) : Covered o K := by
  rcases e with pair|compose|recCase
  · obtain ⟨f,hf,p⟩ := a
    obtain ⟨g,hg,q⟩ := b
    refine ⟨_,hf.ifz (kon 0) (hg.ifz (kon 0) (sqCalc hf.prev hg.prev).succ),?_⟩
    intro x y h
    obtain ⟨m,n,hm,hn,code⟩ := (pair.2 _ _ (num x) (num y)).mp h
    obtain ⟨i,rfl⟩ := nat_witness code.1
    obtain ⟨j,rfl⟩ := nat_witness code.2.1
    obtain rfl := N.ext (code.unique hz (square_code i j))
    have temp : Tracks
        (fun t => if g (cp x t) = 0 then 0 else S (square i (pred (g (cp x t)))))
        (square i j) := by
      apply Tracks.transfer (q x j hn) (tracks_const (square i j))
      · intro t v
        simp only [v,ite_true]
      · intro t v
        simp only [v,ite_eq_right (sn _),pred_s]
    apply Tracks.transfer (p x i hm) temp
    · intro t v
      simp only [v,ite_true]
    · intro t v
      simp only [v,ite_eq_right (sn _),pred_s]
  · obtain ⟨f,hf,p⟩ := a
    obtain ⟨g,hg,q⟩ := b
    refine ⟨_,hg.ifz (kon 0) (hf.ap (hg.prev.pair ident.right)),?_⟩
    intro x y h
    obtain ⟨z,gz,fz⟩ := (compose.2 _ _ (num x) (num y)).mp h
    obtain ⟨i,rfl⟩ := nat_witness (pg'.typed gz).2
    apply Tracks.transfer (q x i gz) (p i y fz)
    · intro t v
      simp only [v,ite_true]
    · intro t v
      simp only [v,ite_eq_right (sn _),pred_s,hi_cp]
  · exact rec_covered a b recCase

theorem covered_bank (ho : Inside o) {O : M.obj} (oracle : Graph o O) :
    ∃ C, closed C ∧ mem O C ∧ ∀ F, mem F C → Covered o F := by
  obtain ⟨C,e⟩ := sep (M.power (ProdObj M M.omega M.omega)) (dCovered ho)
  have enter {F : M.obj} (q : partialGraph F) (d : Covered o F) : mem F C := by
    refine (e F).mpr ⟨(M.power_spec _ _).mpr ?_,d⟩
    intro t ht
    obtain ⟨i,j,hi,hj,p⟩ := q.1 t ht
    obtain rfl := ordered_iff.mp p
    exact pair_mem (nat_iff.mp hi) (nat_iff.mp hj)
  have cover : ∀ F, mem F C → Covered o F := fun F h => ((e _).mp h).2
  refine ⟨C,⟨?_,?_,?_⟩,enter (pg oracle) ?_,cover⟩
  · intro F b
    apply enter _ (basic_covered b)
    rcases b with z|s|l|r
    · exact z.1
    · exact s.1
    · exact l.1
    · exact r.1
  · intro F G K f _ g p c
    apply enter _ (combined_covered (cover _ f) (cover _ g) p c)
    rcases c with z|s|l
    · exact z.1
    · exact s.1
    · exact l.1
  · intro F K f _ r
    exact enter r.1 (min_covered (cover _ f) r)
  · exact liftCoverage (Computes.self ho) fun i _ h => N.ext ((graph_app oracle i).mp h).symm

omit hz in
theorem covered_total {F : M.obj} (a : Covered o F) (t : Graph f F) :
    Computes o f := by
  obtain ⟨g,d,p⟩ := a
  have hit (i : N M) := p i (f i) ((graph_app t _).mpr rfl)
  have test := d.ifz (kon 1) (kon 0)
  have total (i : N M) : ∃ j, (if g (cp i j) = 0 then (1 : N M) else 0) = 0 := by
    obtain ⟨j,h⟩ := (hit i).2
    exact ⟨j,ite_eq_right (by dsimp only at h; rw [h j (refl j)]; exact sn _)⟩
  obtain ⟨b,hb,sel⟩ := Partial.find test total
  apply (d.ap (ident.pair hb)).prev.cong
  intro i
  rcases (hit i).1 (b i) with e|e
  · have ex := sel i
    dsimp only at e
    rw [e,ite_eq_left rfl] at ex
    exact (nz ex).elim
  · dsimp only at e
    rw [e,pred_s]

theorem partial_to_native {G F : M.obj}
    (dg : Graph o G) (df : Graph f F) (r : recursiveIn F G) :
    Computes o f := by
  obtain ⟨C,c,j,k⟩ := covered_bank ⟨G,dg⟩ dg
  exact covered_total (k _ (r _ c j)) df

end IU862.Native.Bridge.Recursive

namespace IU862.Native.Bridge
universe u
variable {M : IU823FO.Model.{u}}

/-- Exact agreement of the two oracle orders, with no assumption on
how large the finite search traces are externally. -/
theorem native_turing_equivalence (r s : IU823FO.Real M) :
    TLe r s ↔ turingLe (encode r) (encode s) := by
  have := native_zf M
  exact ⟨native_turing_le (native_zf M),fun h =>
    Recursive.partial_to_native (encode_graph s) (encode_graph r) h.2.2⟩

end IU862.Native.Bridge
end
