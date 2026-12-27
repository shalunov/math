import IU862BitGraph

open IU16410 IU823FO IU882 Classical IU862.Native.Iteration IU862.Native.Arithmetic
open FirstOrder FirstOrder.Language IU822Internal IU822Internal.Oracle
noncomputable section
namespace IU862.Native.Bridge.Recursive
universe u
variable {M : IU823FO.Model.{u}} {u : M.obj} {f g k : Fn M}
set_option maxHeartbeats 4500000
set_option maxRecDepth 5200

/-- On total functions, require the actual graph to belong to every
§8.2.2 partial recursive closure containing the specified oracle. -/
def Run (u : M.obj) (f : Fn M) := ∃ g, recursiveIn g u ∧ Graph f g

theorem num (n : N M) : nat n.v := nat_iff.mpr n.ok

theorem pg {F : M.obj} (d : Graph f F) : partialGraph F := by
  constructor
  · intro p hp
    obtain ⟨i,rfl⟩ := (d p).mp hp
    exact ⟨_,_,num i,num (f i),ordered_iff.mpr rfl⟩
  · intro i x y hx hy
    obtain ⟨j,e⟩ := (d _).mp (app_iff.mp hx)
    obtain ⟨rfl,_⟩ := op_inj (M:=M) e
    exact ((graph_app d j).mp hx).trans ((graph_app d j).mp hy).symm

theorem run {R : M.obj → M.obj → Prop} (a : computes u R)
    (law : ∀ i : N M, R i.v (f i).v) : Run u f := by
  obtain ⟨G,recG,q,g'⟩ := a
  have e (i : N M) := (g' _ _).mpr (law i)
  refine ⟨G,recG,fun t => ⟨?_,?_⟩⟩
  · intro ht
    obtain ⟨x,y,hx,_,op⟩ := q.1 t ht
    obtain rfl := ordered_iff.mp op
    let i : N M := ⟨x,nat_iff.mp hx⟩
    exact ⟨i,congrArg (M.ordered x) (q.2 x y _ (app_iff.mpr ht) (e i))⟩
  · rintro ⟨i,rfl⟩
    exact app_iff.mp (e i)

theorem Run.congr (a : Run u f) (e : ∀ i, f i = g i) : Run u g := funext e ▸ a

theorem Run.inside (a : Run u f) : Inside f := by
  obtain ⟨G,_,g'⟩ := a
  exact ⟨G,g'⟩

theorem Run.rel (a : Run u f) : ∃ R, computes u R ∧ ∀ i : N M, R i.v (f i).v := by
  obtain ⟨G,r,g'⟩ := a
  exact ⟨app G,⟨G,r,pg g',fun _ _ => Iff.rfl⟩,fun i => (graph_app g' i).mpr rfl⟩

/-- The square pairing used by Oracle.pairCode on the native naturals. -/
def square (a b : N M) :=
  if a < b then plus (times b b) a else plus (plus (times a a) a) b

theorem square_code (a b : N M) : pairCode a.v b.v (square a b).v := by
  refine ⟨num a,num b,num _,?_⟩
  unfold square
  split
  next h =>
    exact Or.inl ⟨h,_,(mul_iff b b).mpr rfl,(add_iff _ a).mpr rfl⟩
  next h =>
    exact Or.inr ⟨h,_,_,(mul_iff a a).mpr rfl,(add_iff _ a).mpr rfl,(add_iff _ b).mpr rfl⟩

theorem numSquare {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    Num A (fun t => square (i t) (j t)) :=
  Num.cond (di.lt dj) ((numTimes dj dj).add di) (((numTimes di di).add di).add dj)

def fst (i : N M) := pick (0 : N M) (fun a => ∃ b, square a b = i)
def snd (i : N M) := pick (0 : N M) (fun b => ∃ a, square a b = i)

variable [hz : M.obj ⊨ zf]
include hz

theorem square_surj (i : N M) : ∃ a b, square a b = i := by
  obtain ⟨x,y,c⟩ := pairCode_surj hz (num i)
  let a : N M := ⟨x,nat_iff.mp c.1⟩
  let b : N M := ⟨y,nat_iff.mp c.2.1⟩
  exact ⟨a,b,N.ext ((square_code a b).unique hz c)⟩

theorem square_inj {a b c d : N M} (h : square a b = square c d) : a = c ∧ b = d := by
  have q := square_code a b
  rw [h] at q
  obtain ⟨e,v⟩ := q.inj hz (square_code c d)
  exact ⟨N.ext e,N.ext v⟩

theorem fst_square (a b : N M) : fst (square a b) = a := by
  unfold fst
  exact pick_spec (p:=fun x => ∃ y, square x y = square a b) ⟨b,rfl⟩
    (fun _ ⟨_,e⟩ => (square_inj e).1)

theorem snd_square (a b : N M) : snd (square a b) = b := by
  unfold snd
  exact pick_spec (p:=fun x => ∃ y, square y x = square a b) ⟨a,rfl⟩
    (fun _ ⟨_,e⟩ => (square_inj e).2)

theorem Run.ident : Run u id :=
  run (id_computed hz u) (fun i => ⟨num i,rfl⟩)

theorem Run.kon (n : N M) : Run u (fun _ => n) :=
  run (const_computed hz u (num n)) (fun i => ⟨num i,rfl⟩)

theorem Run.ap (a : Run u f) (b : Run u g) : Run u (fun i => f (g i)) := by
  obtain ⟨_,p,hp⟩ := a.rel
  obtain ⟨_,q,hq⟩ := b.rel
  exact run (q.comp hz p) (fun i => ⟨_,hq i,hp _⟩)

theorem Run.succ (a : Run u f) : Run u (fun i => S (f i)) :=
  (run (f:=S) (succ_computed hz u) (fun i => ⟨num i,succ_iff.mpr rfl⟩)).ap a

theorem Run.pack (a : Run u f) (b : Run u g) : Run u (fun i => square (f i) (g i)) := by
  obtain ⟨_,p,hp⟩ := a.rel
  obtain ⟨_,q,hq⟩ := b.rel
  exact run (p.pair hz q) (fun i => ⟨_,_,hp i,hq i,square_code _ _⟩)

theorem Run.add (a : Run u f) (b : Run u g) : Run u (fun i => plus (f i) (g i)) := by
  obtain ⟨_,p,hp⟩ := (a.pack b).rel
  exact run (p.comp hz (sum_computed hz u)) (fun i =>
    ⟨_,hp i,_,_,square_code _ _,(add_iff _ _).mpr rfl⟩)

theorem Run.fst (a : Run u f) : Run u (fun i => Recursive.fst (f i)) := by
  apply Run.ap _ a
  apply run (first_computed hz u)
  intro i
  obtain ⟨x,y,rfl⟩ := square_surj i
  rw [fst_square]
  exact ⟨_,square_code _ _⟩

theorem Run.snd (a : Run u f) : Run u (fun i => Recursive.snd (f i)) := by
  apply Run.ap _ a
  apply run (second_computed hz u)
  intro i
  obtain ⟨x,y,rfl⟩ := square_surj i
  rw [snd_square]
  exact ⟨_,square_code _ _⟩

/-- A total native trace gives the literal §8.2.2 primitive run. The
two square-packed arguments supplied to the step graph are internal. -/
theorem Run.loop_rule {b n : Fn M} {t : N M → Fn M}
    (s : N M → N M → N M → N M)
    (hb : Run u b) (hn : Run u n)
    (hs : Run u (fun i => s (Recursive.fst i) (Recursive.fst (Recursive.snd i)) (Recursive.snd (Recursive.snd i))))
    (d : ∀ x, Inside (t x)) (z : ∀ x, t x 0 = b x)
    (step : ∀ x i, t x (S i) = s x i (t x i)) :
    Run u (fun i => t i (n i)) := by
  obtain ⟨_,p,hp⟩ := (Run.ident.pack hn).rel
  obtain ⟨B,rb,gb⟩ := hb
  obtain ⟨G,rg,gg⟩ := hs
  apply run (p.comp hz (prec_computed hz rb rg (pg gb) (pg gg)))
  intro x
  obtain ⟨w,q⟩ := d x
  have dt : Num (base M) (fun y => t x (asN M y)) := by
    rw [← q.fun_eq]
    exact Num.val (V.const _) (Num.norm (V.root M))
  obtain ⟨T,g,readT⟩ := finite_values (S (n x)) (t x) dt
  refine ⟨_,hp x,x.v,(n x).v,(0 : N M).v,M.omega,(S (n x)).v,T,(b x).v,
    square_code _ _,zero_iff.mpr rfl,native_omega M,succ_iff.mpr rfl,g,
    (graph_app gb x).mpr rfl,?_,readT _ (IU823FO.next _),?_⟩
  · exact z x ▸ readT 0 (ltS.mpr (zle _))
  · intro y hy
    let i : N M := ⟨y,nat_sub_omega (n x) _ hy⟩
    have h : i < n x := hy
    refine ⟨(S i).v,_,_,_,_,succ_iff.mpr rfl,readT i (ltS.mpr (.inr h)),
      readT (S i) (ltS.mpr (Sle.mpr h)),square_code i (t x i),square_code x _,
      (graph_app gg (square x (square i (t x i)))).mpr ?_⟩
    simp only [fst_square,snd_square,step]

theorem Run.loop {b n : Fn M} (s : N M → N M → N M → N M)
    (hb : Run u b) (hn : Run u n)
    (hs : Run u (fun i => s (Recursive.fst i) (Recursive.fst (Recursive.snd i)) (Recursive.snd (Recursive.snd i))))
    (d : ∀ x, Step (s x)) :
    Run u (fun i => iter (b i) (s i) (n i)) := by
  apply Run.loop_rule (t:=fun x => iter (b x) (s x)) s hb hn hs _
    (fun x => iter_zero _ (d x)) (fun x => iter_succ _ (d x))
  intro x
  apply graph_exists
  apply Num.iter (s:=fun _ => s x) (Num.const _) (Num.norm (V.root M))
  exact d x (Num.norm (V.last _).up) (Num.norm (V.last _))

theorem Run.ifz (a : Run u f) (b : Run u g) (c : Run u k) :
    Run u (fun i => if f i = 0 then g i else k i) := by
  apply Run.loop_rule (t:=fun x j => if j = 0 then g x else k x)
    (fun x _ _ => k x) b a (c.ap Run.ident.fst)
  · intro x
    exact graph_exists (Num.cond ((Num.norm (V.root M)).eq (Num.const 0))
      (Num.const (g x)) (Num.const (k x)))
  · intro x
    exact ite_eq_left rfl
  · intro x i
    exact ite_eq_right (sn i)

theorem Run.pre (a : Run u f) : Run u (fun i => IU823FO.pred (f i)) :=
  Run.loop (fun _ i _ => i) (Run.kon 0) a Run.ident.snd.fst (fun _ _ _ _ _ h _ => h)

theorem Run.triangle (a : Run u f) : Run u (fun i => tri (f i)) :=
  Run.loop (fun _ i v => plus v (S i)) (Run.kon 0) a
    (Run.ident.snd.snd.add Run.ident.snd.fst.succ) (fun _ => stT)

theorem Run.cantor (a : Run u f) (b : Run u g) : Run u (fun i => cp (f i) (g i)) :=
  (a.add b).triangle.add b

/-- Enumerate the diagonals of the native pairing as a square-coded
pair. Each transition increments the native index exactly once. -/
def advance (p : N M) :=
  if fst p = 0 then square (S (snd p)) 0 else square (IU823FO.pred (fst p)) (S (snd p))

theorem advance_eq (i : N M) :
    square (lo (S i)) (hi (S i)) = advance (square (lo i) (hi i)) := by
  obtain ⟨a,b,rfl⟩ := cp_onto i
  simp only [lo_cp,hi_cp,advance,fst_square,snd_square]
  rcases casesN a with rfl|⟨a,rfl⟩
  · have e : S (cp 0 b) = cp (S b) 0 := by simp only [cp,zp,p0,ts,ps]
    rw [e,lo_cp,hi_cp,ite_eq_left rfl]
  · have e : S (cp (S a) b) = cp a (S b) := by simp only [cp,sp,ps]
    rw [e,lo_cp,hi_cp,ite_eq_right (sn _),pred_s]

theorem Run.inverse (a : Run u f) :
    Run u (fun i => square (lo (f i)) (hi (f i))) := by
  have q : Run u (fun i => advance i) :=
    Run.ident.fst.ifz (Run.ident.snd.succ.pack (Run.kon _))
      (Run.ident.fst.pre.pack Run.ident.snd.succ)
  apply Run.loop_rule (t:=fun _ i => square (lo i) (hi i)) (fun _ _ p => advance p)
    (Run.kon _) a (q.ap Run.ident.snd.snd) _ (fun _ => rfl) (fun _ => advance_eq)
  intro _
  let j := Num.norm (V.root M)
  exact graph_exists (numSquare j.lo j.hi)

theorem Run.low (a : Run u f) : Run u (fun i => lo (f i)) :=
  a.inverse.fst.congr (fun _ => fst_square _ _)

theorem Run.high (a : Run u f) : Run u (fun i => hi (f i)) :=
  a.inverse.snd.congr (fun _ => snd_square _ _)

/-- A completed search records all tests up to and including its first zero. -/
theorem search_spec {G : M.obj}
    (g : Graph (fun x => f (cp (fst x) (snd x))) G)
    (d : Inside f) (i n : N M) :
    searchRun G i.v n.v ↔ f (cp i n) = 0 ∧ ∀ j, j < n → f (cp i j) ≠ 0 := by
  have entry (j : N M) : app G (square i j).v (f (cp i j)).v := by
    apply (graph_app g _).mpr
    simp only [fst_square,snd_square]
  constructor
  · rintro ⟨len,w,T,z,hlen,hw,ht,hz',hd,allT,noneT⟩
    obtain rfl := succ_iff.mp hlen
    obtain rfl := zero_iff.mp hz'
    have readT (j : N M) (hj : j ≤ n) : app T j.v (f (cp i j)).v := by
      obtain ⟨k,v,p,gv,tv⟩ := allT j.v (ltS.mpr hj)
      have e := p.unique hz (square_code i j)
      subst k
      exact (pg g).2 _ _ _ gv (entry j) ▸ tv
    refine ⟨N.ext (app_unique ht (readT n (refl _)) hd),?_⟩
    intro j hj eq
    have e := readT j (.inr hj)
    rw [eq] at e
    exact noneT _ hj e
  · rintro ⟨atN,earlier⟩
    have df : Num (base M) (fun j => f (cp i (asN M j))) :=
      (FnV.fixed d).call ((Num.const i).cp (Num.norm (V.root M)))
    obtain ⟨T,t,et⟩ := finite_values (S n) (fun j => f (cp i j)) df
    refine ⟨(S n).v,M.omega,T,(0 : N M).v,succ_iff.mpr rfl,native_omega M,t,
      zero_iff.mpr rfl,atN ▸ et n (IU823FO.next n),?_,?_⟩
    · intro x hx
      let j : N M := ⟨x,nat_sub_omega (S n) x hx⟩
      exact ⟨_,_,square_code i j,entry j,et j hx⟩
    · intro x hx atZ
      let j : N M := ⟨x,nat_sub_omega n x hx⟩
      exact earlier j hx (N.ext (app_unique t (et j (ltS.mpr (.inr hx))) atZ))

theorem Run.minimum {t : Fn M} (a : Run u f) (dt : Inside t)
    (ok : ∀ i, f (cp i (t i)) = 0 ∧ ∀ j, j < t i → f (cp i j) ≠ 0) :
    Run u t := by
  obtain ⟨G,r,g'⟩ := a.ap (Run.ident.fst.cantor Run.ident.snd)
  refine ⟨graphOf t,search_recursiveIn ?_ (pg g') r,dt.graph⟩
  refine ⟨pg dt.graph,?_⟩
  intro x y hx hy
  let i : N M := ⟨x,nat_iff.mp hx⟩
  let j : N M := ⟨y,nat_iff.mp hy⟩
  refine (graph_app dt.graph i).trans (Iff.trans ?_ (search_spec g' a.inside i j).symm)
  change j.v = (t i).v ↔ _
  constructor
  · intro e
    exact (N.ext e).symm ▸ ok i
  · rintro ⟨atJ,earlier⟩
    rcases total j (t i) with (e|lt)|gt
    · exact congrArg N.v e
    · exact ((ok i).2 j lt atJ).elim
    · exact (earlier _ gt (ok i).1).elim

theorem Run.native_iter (a : Run u f) (b : Run u g) :
    Run u (fun i => iter (f (lo i)) (fun j k => g (cp (lo i) (cp j k))) (hi i)) := by
  let r := Run.ident (u:=u)
  apply Run.loop (fun i j k => g (cp (lo i) (cp j k))) (a.ap r.low) r.high
    (b.ap (r.fst.low.cantor (r.snd.fst.cantor r.snd.snd)))
  intro i Γ A j k hj hk
  exact (FnV.fixed b.inside).call ((Num.const _).cp (hj.cp hk))

/-- Separate the genuine partial-recursive oracle closure inside a bound
for graphs on omega. Native instruction induction can now use that set. -/
theorem internal_bank (u : M.obj) :
    ∃ W, ∀ t : Fn M, Table W t ↔ Run u t := by
  have d : (Set.univ : Set M.obj).Definable₁ L {G | recursiveIn G u} :=
    Code.parameters (M:=M.obj) (n:=1) (k:=1)
      (Code.drecursiveIn (α:=Fin 1 ⊕ Fin 1) (.inr 0) (.inl 0)) ![u]
  obtain ⟨W,e⟩ := zf_separation hz (M.power (M.power (M.power M.omega))) d
  refine ⟨W,fun t => ⟨?_,?_⟩⟩
  · rintro ⟨G,b,g'⟩
    exact ⟨G,((e _).mp b).2,g'⟩
  · rintro ⟨G,r,g'⟩
    exact ⟨G,(e _).mpr ⟨IU823FO.graph_bound g',r⟩,g'⟩

theorem native_computes {o t : Fn M} {O : M.obj} (oracle : Graph o O)
    (h : Computes o t) : Run O t := by
  obtain ⟨W,w⟩ := internal_bank O
  apply (w t).mp
  apply h.2 W
  intro k d ins
  apply (w _).mpr
  rcases ins with rfl|rfl|⟨n,rfl⟩|⟨f,a,action⟩|⟨f,g,a,b,action⟩|⟨f,g,l,a,b,c,rfl⟩
  · exact ⟨_,recursiveIn.refl O,oracle⟩
  · exact Run.ident
  · exact Run.kon n
  · have r := (w _).mp a
    rcases action with rfl|rfl|rfl|least
    · exact r.succ
    · exact r.low
    · exact r.high
    · exact r.minimum d least
  · have r := (w _).mp a
    have s := (w _).mp b
    rcases action with rfl|rfl|rfl
    · exact r.ap s
    · exact r.cantor s
    · exact r.native_iter s
  · exact ((w _).mp a).ifz ((w _).mp b) ((w _).mp c)

end IU862.Native.Bridge.Recursive

namespace IU862.Native.Bridge
universe u
variable {M : IU823FO.Model.{u}}

/-- The total native reducibility on subsets of omega implies the
partial-graph reducibility on their binary-function codes. -/
theorem native_turing_le (hz : M.obj ⊨ zf) {r s : IU823FO.Real M} (e : TLe r s) :
    turingLe (encode r) (encode s) := by
  obtain ⟨G,h,g⟩ := Recursive.native_computes (encode_graph s) e
  exact ⟨encode_binary r,encode_binary s,(g.eq (encode_graph r)) ▸ h⟩

end IU862.Native.Bridge
end
