import FirstJump.Internal.Shifted
import RR.ModelSpecialize

/-! Uniform observation of the first shifted program on the full seed tape. The model's closure compiler normally hides the
instruction index. The private fixed-index forms below specialize the
rule proofs from YuCertificates and YuCompiler at the pinned stock
revision. Their indices do not depend on the oracle supplied later. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 IU8114.Finite
open RR.Internal.Listing (blank zero_bit)
open RR.Internal.Representation (fixed_comp)
noncomputable section
namespace FirstJump.ObservedProgram
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {X : Real M} {p q l : Fn M} {a b : N M}

private theorem fixed_baseCode {x : Real M} {e : N M} {p : Fn M}
    (z : ∀ t i y, Rule x t e i y ↔ y = p i) : Implements x e p := by
  intro i y; refine ⟨?_,fun g => Finite.insert (Finite.empty _) ((z _ _ _).mpr g.symm)⟩
  rintro ⟨t,v,u⟩
  exact ((z _ _ _).mp (v _ _ _ u)).symm

private theorem fixed_unary (h : Implements X a p) (g : Fn M) {c : N M}
    (z : ∀ t i y, Rule X t c i y ↔ ∃ v, Row t a i v ∧ y = g v) :
    Implements X c (fun i => g (p i)) := by
  intro i y; constructor
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,d⟩ := (z _ _ _).mp (v _ _ _ u)
    exact (congrArg g (h.read v r)).trans d.symm
  rintro rfl
  obtain ⟨t,v,r⟩ := h.gives i
  exact Finite.insert v ((z _ _ _).mpr ⟨_,r,rfl⟩)

private theorem fixed_pair_code (h : Implements X a p) (g : Implements X b q) :
    Implements X (Finite.pair a b) (fun i => cp (p i) (q i)) := by
  intro i y; constructor
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,n,d,s⟩ := (rule_pair _ _ _ _ _ _).mp (v _ _ _ u)
    dsimp only
    rw [h.read v r,g.read v d,s]
  rintro rfl
  obtain ⟨t,v,r⟩ := g.gives i
  obtain ⟨s,u,d⟩ := h.gives i
  obtain ⟨_,w,j,k⟩ := merge v u
  exact Finite.insert w ((rule_pair _ _ _ _ _ _).mpr ⟨_,k _ _ _ d,_,j _ _ _ r,rfl⟩)

private theorem fixed_branch_code (h : Implements X a p) (g : Implements X b q) (l₀ : Implements X c l) :
    Implements X (branch a b c) (fun i => if p i = 0 then q i else l i) := by
  intro i y; constructor
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,d⟩ := (rule_branch _ _ _ _ _ _ _).mp (v _ _ _ u)
    dsimp only
    rw [h.read v r]
    by_cases z : m = 0
    · rw [ite_eq_left z] at d ⊢
      exact g.read v d
    rw [ite_eq_right z] at d ⊢
    exact l₀.read v d
  rintro rfl
  dsimp only
  obtain ⟨t,v,r⟩ := h.gives i
  by_cases z : p i = 0
  · obtain ⟨s,u,d⟩ := g.gives i
    obtain ⟨_,w,j,k⟩ := merge v u
    exact Finite.insert w ((rule_branch _ _ _ _ _ _ _).mpr ⟨_,j _ _ _ r,by
      rw [ite_eq_left z,ite_eq_left z]; exact k _ _ _ d⟩)
  obtain ⟨s,u,d⟩ := l₀.gives i
  obtain ⟨_,w,j,k⟩ := merge v u
  exact Finite.insert w ((rule_branch _ _ _ _ _ _ _).mpr ⟨_,j _ _ _ r,by
    rw [ite_eq_right z,ite_eq_right z]; exact k _ _ _ d⟩)

private theorem fixed_search_code (h : Implements X a p)
    (d : ∀ i, p (cp i (q i)) = 0 ∧ ∀ j, j < q i → p (cp i j) ≠ 0) :
    Implements X (search a) q := by
  intro i y; constructor
  · rintro ⟨t,v,r⟩
    obtain ⟨z,g⟩ := (rule_search _ _ _ _ _).mp (v _ _ _ r)
    apply anti ((total _ _).resolve_right (fun e => (d i).2 y e (h.read v z)))
    apply (total _ _).resolve_right
    intro u
    obtain ⟨_,p,l⟩ := g (q i) u
    exact l ((h.read v p).symm.trans (d i).1)
  rintro rfl
  obtain ⟨t,v,r⟩ := search_rows h (S (q i)) i
  apply Finite.insert v
  apply (rule_search _ _ _ _ _).mpr
  obtain ⟨y,g⟩ := r (q i) (next _)
  have z := (h.read v g).symm.trans (d i).1
  refine ⟨z ▸ g,fun j e => ?_⟩
  obtain ⟨u,f⟩ := r j (trans e (next _))
  exact ⟨u,f,fun w => (d i).2 j e ((h.read v f).trans w)⟩

private theorem fixed_rec_code (h : Implements X a p) (g : Implements X b q)
    (u : Inside (recValue p q)) (v : Inside q) :
    Implements X (prec a b) (recValue p q) := by
  let f := recValue p q
  have step (i : N M) : Step (M:=M) (fun j z => q (cp (lo i) (cp j z))) :=
    fun j z => (FnV.fixed v).call ((Num.const _).cp (j.cp z))
  have correct (n : N M) :
      ∀ i, hi i = n → ∀ y, Out X (prec a b) i y ↔ f i = y := by
    apply D.ind (r:=fun n => ∀ i, hi i = n → ∀ y, Out X (prec a b) i y ↔ f i = y) _ _ _ n
    · apply D.allN
      let i := Num.norm (V.last (base M))
      apply D.imp (i.hi.eq (Num.norm (V.root M)).up)
      apply D.allN
      let y := Num.norm (V.last (base M).up)
      exact (outD X (Num.const _) i.up y).iff (((FnV.fixed u).call i.up).eq y)
    · intro i e y
      have w : f i = p (lo i) := by unfold f recValue; rw [e,iter_zero _ (step i)]
      rw [w]
      constructor
      · rintro ⟨t,d,c⟩
        have m := (rule_prec _ _ _ _ _ _).mp (d _ _ _ c)
        rw [ite_eq_left e] at m
        exact h.read d m
      rintro rfl
      obtain ⟨t,d,c⟩ := h.gives (lo i)
      exact Finite.insert d ((rule_prec _ _ _ _ _ _).mpr (by rw [ite_eq_left e]; exact c))
    intro j ih i e y
    let z := cp (lo i) j
    have hz := ih z (hi_cp _ _)
    have w : f i = q (cp (lo i) (cp j (f z))) := by
      unfold f recValue z
      simp only [e,lo_cp,hi_cp]
      rw [iter_succ _ (step i)]
    have r (t y : N M) : Rule X t (prec a b) i y ↔
        ∃ m, Row t (prec a b) z m ∧ Row t b (cp (lo i) (cp j m)) y := by
      rw [rule_prec,e,ite_eq_right (sn _),pred_s]
    constructor
    · rintro ⟨t,d,c⟩
      obtain ⟨m,y₁,y₂⟩ := (r t y).mp (d _ _ _ c)
      rw [w,(hz m).mp ⟨t,d,y₁⟩]
      exact g.read d y₂
    rintro rfl
    rw [w]
    obtain ⟨t,d,c⟩ := (hz _).mpr rfl
    obtain ⟨s,k,l⟩ := g.gives (cp (lo i) (cp j (f z)))
    obtain ⟨_,a',b',c'⟩ := merge d k
    exact Finite.insert a' ((r _ _).mpr ⟨_,b' _ _ _ c,c' _ _ _ l⟩)
  exact fun i => correct _ i rfl

/-- Computation of a numerical map using a fixed blank tape can be
compiled to a single program ignoring its oracle, even at model indices. -/
private def Independent (f : Fn M) :=
  ∃ i : N M, ∀ r : Real M, Implements r i f

private theorem stableD {Γ : Type u} {A : Ctx M Γ} {t : Γ → Fn M} (h : FnV A t) :
    D A (fun z => Independent (t z)) := by
  apply D.exN
  apply D.allR
  apply D.allN
  apply D.allN
  let v := (Num.norm (V.last A)).up.up.up
  let r := (RV.view (V.last A.up)).up.up
  let i := (Num.norm (V.last A.up.up)).up
  let y := Num.norm (V.last A.up.up.up)
  exact (Program.evalD r v i y).iff ((h.up.up.up.up.call i).eq y)

private theorem independentSet (M : Model.{u}) :
    ∃ W : M.obj, ∀ f, Table W f ↔ Inside f ∧ Independent f := by
  obtain ⟨W,u⟩ := sep (M.power (M.power (M.power M.omega)))
    (p:=fun z => Independent (val M z)) (stableD (FnV.rd (V.root _)))
  refine ⟨W,fun f => ⟨?_,?_⟩⟩
  · rintro ⟨z,m,g⟩
    exact ⟨⟨z,g⟩,g.fun_eq ▸ ((u z).mp m).2⟩
  rintro ⟨⟨z,g⟩,p⟩
  exact ⟨z,(u z).mpr ⟨graph_bound g,by rwa [g.fun_eq]⟩,g⟩

private theorem independent (h : Computes (bit (blank M)) p) : Independent p := by
  obtain ⟨W,w⟩ := independentSet M
  have c : Closed (bit (blank M)) W := by
    intro t u m
    apply (w t).mpr
    refine ⟨u,?_⟩
    rcases m with rfl|rfl|⟨y,rfl⟩|⟨f,fW,r⟩|⟨f,g,fW,gW,r⟩|⟨f,g,l,fW,gW,lW,rfl⟩
    · exact ⟨Finite.const 0,fun X => fixed_baseCode (fun t i y => by
        rw [zero_bit];exact rule_const X t 0 i y)⟩
    · exact ⟨arg M,fun X => fixed_baseCode (rule_arg X)⟩
    · exact ⟨Finite.const y,fun X => fixed_baseCode (fun t => rule_const X t y)⟩
    · obtain ⟨a,d⟩ := ((w _).mp fW).2
      rcases r with rfl|rfl|rfl|r
      · exact ⟨incr a,fun X => fixed_unary (d X) S (fun t => rule_incr X t a)⟩
      · exact ⟨projL a,fun X => fixed_unary (d X) lo (fun t => rule_projL X t a)⟩
      · exact ⟨projR a,fun X => fixed_unary (d X) hi (fun t => rule_projR X t a)⟩
      exact ⟨search a,fun X => fixed_search_code (d X) r⟩
    · obtain ⟨_,a,d⟩ := (w _).mp fW
      obtain ⟨v,b,e⟩ := (w _).mp gW
      rcases r with rfl|rfl|rfl
      · exact ⟨Finite.comp a b,fun X => fixed_comp (d X) (e X)⟩
      · exact ⟨Finite.pair a b,fun X => fixed_pair_code (d X) (e X)⟩
      exact ⟨prec a b,fun X => fixed_rec_code (d X) (e X) u v⟩
    obtain ⟨_,a,d⟩ := (w _).mp fW
    obtain ⟨_,b,e⟩ := (w _).mp gW
    obtain ⟨_,c,z⟩ := (w _).mp lW
    exact ⟨branch a b c,fun X => fixed_branch_code (d X) (e X) (z X)⟩
  exact ((w _).mp (h.2 W c)).2

open FirstJump.Internal.Shifted (Emits level level_iff_trials)
open Computes

/-- At every internal length, read the prescribed prefix by the
primitive recursion instruction, accumulating bits in a model word. -/
private theorem prefixes (M : Model.{u}) : ∃ e, ∀ x : Real M, Implements x e (Cyl x) := by
  let z := Finite.projR (arg M)
  let step := Finite.pair (Finite.comp (ask M) (Finite.projL z)) (Finite.projR z)
  refine ⟨Finite.pair (arg M) (Finite.comp (prec (Finite.const 0) step)
    (Finite.pair (Finite.const 0) (arg M))),fun x => ?_⟩
  have h : Implements x (ask M) (bit x) := fixed_baseCode (rule_ask _)
  let f := fun t => cp (bit x (lo (hi t))) (hi (hi t))
  have g : Implements x (arg M) id := fixed_baseCode (rule_arg _)
  have r : Implements x z hi := fixed_unary g hi (fun t => rule_projR _ t _)
  have i : Implements x (Finite.const 0) (fun _ => 0) :=
    fixed_baseCode (fun t => rule_const _ t _)
  have j : Implements x step f := fixed_pair_code
    (fixed_comp h (fixed_unary r lo (fun t => rule_projL _ t _)))
    (fixed_unary r hi (fun t => rule_projR _ t _))
  have d : Computes (bit x) f :=
    ((Computes.self (bitIn x)).ap ident.right.left).pair ident.right.right
  have p := fixed_rec_code i j (((kon 0).prim d).1) d.1
  have v := fixed_pair_code g (fixed_comp p (fixed_pair_code i g))
  have eq : (fun t => cp t (recValue (fun _ => 0) f (cp 0 t))) = Cyl x := by
    funext t
    simp only [recValue,f,hi_cp,lo_cp,Cyl,IU823FO.tab,stack]
  rw [← eq]
  exact v

private def depth (i : N M) := lo (lo (hi i))

/-- The input to this numerical test pairs the request with an actual
finite prefix. Its executable side conditions use no further oracle. -/
private def inspect (a r : N M) :=
  let i := lo r
  let t := hi i
  if Emits (sample (hi r)) a (lo i) t then cp 1 (hi (hi t)) else 0

private theorem inspectPC (a : N M) : Computes (bit (blank M)) (inspect a) := by
  let i := (ident (o:=bit (blank M))).left
  let t := i.right
  have p := RR.Internal.Joint.table_check ident.right t.left
  have q := rowPC t.left (kon a) (i.left.pair t.right.left) ((kon 1).pair t.right.right)
  exact (p.both q).choose ((kon 1).pair t.right.right) (kon 0)

private def stream (a : N M) (x : Real M) (i : N M) :=
  inspect a (cp i (Cyl x (depth i)))

private theorem stream_in (a : N M) (x : Real M) : Inside (stream a x) := by
  let i := Num.norm (V.root M)
  exact graph_exists ((FnV.fixed (inspectPC a).1).call (i.cp (cylD (RV.const x) i.hi.lo.lo)))

private theorem stream_exact {A : Real M} (h : Enumerates (stream a X) A)
    (n : N M) (w : Real M) : OpenAt A n w ↔ level X a n w := by
  have tested (t : N M) :
      stream a X (cp n t) =
        if Emits X a n t then cp 1 (hi (hi t)) else 0 := by
    have h₀ := RR.Internal.Joint.verified_local (t:=lo t)
      (agreeCyl (sample_mem (Cyl X (lo (lo t)))))
    simp only [stream,inspect,depth,lo_cp,hi_cp,Emits,h₀]
  rw [level,level_iff_trials]
  constructor
  · rintro ⟨u,g,r⟩
    obtain ⟨q,e⟩ := (h _ _).mp g
    rw [tested] at e
    split at e
    · rename_i p
      exact ⟨q,p,(cp_inj e).2.symm ▸ r⟩
    exact (tagged_ne _ e).elim
  rintro ⟨q,t,r⟩
  exact ⟨_,(h _ _).mpr ⟨q,(tested q).trans (ite_eq_left t)⟩,r⟩

/-- One total enumeration program is fixed before the oracle is given.
It implements the original shifted program's open levels on every oracle. -/
theorem program (a : N M) :
    ∃ i : N M, ∀ X : Real M, ∃ g A,
      Finite.Implements X i g ∧ Enumerates g A ∧
      ∀ n w, OpenAt A n w ↔ level X a n w := by
  obtain ⟨e,h⟩ := prefixes M
  obtain ⟨d,p⟩ := independent (show Computes (bit (blank M)) depth from ident.right.left.left)
  obtain ⟨b,j⟩ := independent (inspectPC a)
  refine ⟨Finite.comp b (Finite.pair (arg M) (Finite.comp e d)),fun X => ?_⟩
  have i : Implements X (arg M) id := fixed_baseCode (rule_arg _)
  obtain ⟨A,k⟩ := represents (stream_in a X)
  exact ⟨_,A,fixed_comp (j _) (fixed_pair_code i (fixed_comp (h X) (p _))),k,
    stream_exact k⟩

end FirstJump.ObservedProgram
