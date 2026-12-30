import SharpActualEMTicketR3Prelude
import SharpActualEMCompiler
import SharpDecodedDefFirstOrder
import SharpMarkedFiniteLex

-- Layer 10, SharpActualCanonicalTermTickets.lean, lines 516–620.
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_actual_finite_lex_order {U R n : V.obj} (wo : SharpActualSetWellorder V U R)
    (nw : V.mem n V.omega) :
    ∃ F S, (∀ f, V.mem f F ↔ V.Map f n U) ∧ SharpActualSetWellorder V F S ∧
      ∀ f g, V.atPair S f g ↔ V.mem f F ∧ V.mem g F ∧ sharpInternalLex V R n f g := by
  obtain ⟨F,ff⟩ := V.map_space n U
  obtain ⟨S,r⟩ := V.relate F F (push R (V.env n))
    (fun s => sharpInternalLex V (s 2) (s 3) (s 0) (s 1))
    (by change V.D (fun s => sharpInternalLex V (s 5) (s 6) (s 0) (s 1));
        exact sharp_internal_lex_def V 5 6 0 1)
  change V.Rel F F S (sharpInternalLex V R n) at r
  have read (f g : V.obj) : V.atPair S f g ↔ V.mem f F ∧ V.mem g F ∧ sharpInternalLex V R n f g :=
    ⟨fun h => by
      obtain ⟨a,b,af,bf,eq⟩ := r.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨af,bf,(r.2 _ _ af bf).mp h⟩,
      fun ⟨af,bf,h⟩ => (r.2 _ _ af bf).mpr h⟩
  have least (X : V.obj) (sub : V.sub X F) (used : ∃ p, V.mem p X) :
      ∃ f, V.mem f X ∧ ∀ g, V.mem g X → f = g ∨ V.atPair S f g := by
    obtain ⟨f,fx,lf⟩ := sharp_internal_finite_lex_well V wo.least n nw X
      (fun g gx => (ff g).mp (sub g gx)) used
    exact ⟨f,fx,fun g gx => (lf g gx).elim Or.inl (fun h => .inr ((read _ _).mpr ⟨sub _ fx,sub _ gx,h⟩))⟩
  have step (f g h : V.obj) (fF : V.mem f F) (gF : V.mem g F) (hF : V.mem h F)
      (fg : sharpInternalLex V R n f g) (gh : sharpInternalLex V R n g h) :
      sharpInternalLex V R n f h := by
    obtain ⟨i,x,y,in',fi,fx,gy,xy⟩ := fg
    obtain ⟨j,y',z,jn',gj,gy',hz,yz⟩ := gh
    let fm := (ff _).mp fF
    let gm := (ff _).mp gF
    let hm := (ff _).mp hF
    have on := ord_mem V.omega_ord nw
    rcases on.2.2 _ _ in' jn' with eq|ij|ji
    · subst j
      have ey := (map_at gm gy).symm.trans (map_at gm gy')
      subst y'
      exact ⟨i,x,z,in',fun k w ki => (fi k w ki).trans (gj k w ki),fx,hz,
        wo.trans x y z (pair_domain fm fx).2 (pair_domain gm gy).2 (pair_domain hm hz).2 xy yz⟩
    · exact ⟨i,x,y,in',fun k w ki => (fi k w ki).trans (gj k w ((ord_mem on jn').1 _ ij _ ki)),
        fx,(gj i y ij).mp gy,xy⟩
    · exact ⟨j,y',z,jn',fun k w kj => (fi k w ((ord_mem on in').1 _ ji _ kj)).trans (gj k w kj),
        (fi j y' ji).mpr gy',hz,yz⟩
  refine ⟨F,S,ff,⟨?_,?_,?_,least⟩,read⟩
  · intro f fF h
    obtain ⟨i,x,y,_,_,fx,fy,xy⟩ := ((read _ _).mp h).2.2
    have fm := (ff _).mp fF
    have e := (map_at fm fx).symm.trans (map_at fm fy)
    exact wo.irrefl x (pair_domain fm fx).2 (e.symm ▸ xy)
  · intro f g h fF gF hF fg gh
    exact (read _ _).mpr ⟨fF,hF,step f g h fF gF hF ((read _ _).mp fg).2.2 ((read _ _).mp gh).2.2⟩
  · intro f g fF gF
    have pair : V.sub (V.pair f g) F := fun x hx =>
      ((V.laws.pair_spec _ _ _).mp hx).elim (fun e => e.symm ▸ fF) (fun e => e.symm ▸ gF)
    obtain ⟨x,xp,u⟩ := least (V.pair f g) pair ⟨f,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
    rcases (V.laws.pair_spec _ _ _).mp xp with rfl|rfl
    · rcases u g ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) with e|h
      · exact .inl e
      · exact .inr (.inl h)
    · rcases u f ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) with e|h
      · exact .inl e.symm
      · exact .inr (.inr h)

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_actual_ordinal_wellorder {u : V.obj} (o : V.Ordinal u) :
    ∃ R, SharpActualSetWellorder V u R ∧
      ∀ x y, V.atPair R x y ↔ V.mem x u ∧ V.mem y u ∧ V.mem x y := by
  obtain ⟨R,r⟩ := V.relate u u (V.env u) (fun s => V.mem (s 0) (s 1)) (by int16410)
  change V.Rel u u R V.mem at r
  have read (x y : V.obj) : V.atPair R x y ↔ V.mem x u ∧ V.mem y u ∧ V.mem x y :=
    ⟨fun h => by
      obtain ⟨a,b,au,bu,e⟩ := r.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact ⟨au,bu,(r.2 _ _ au bu).mp h⟩,
      fun ⟨xu,yu,e⟩ => (r.2 _ _ xu yu).mpr e⟩
  refine ⟨R,⟨?_,?_,?_,?_⟩,read⟩
  · intro x xu h
    exact IU16410.not_self V _ ((read _ _).mp h).2.2
  · intro x y z xu yu zu xy yz
    exact (read _ _).mpr ⟨xu,zu,(ord_mem o zu).1 _ ((read _ _).mp yz).2.2 _ ((read _ _).mp xy).2.2⟩
  · intro x y xu yu
    rcases o.2.2 _ _ xu yu with eq|lt|gt
    · exact .inl eq
    · exact .inr (.inl ((read _ _).mpr ⟨xu,yu,lt⟩))
    · exact .inr (.inr ((read _ _).mpr ⟨yu,xu,gt⟩))
  · intro X sub ex
    obtain ⟨x,xx,min⟩ := V.laws.foundation X (nonempty_set (Classical.choose_spec ex))
    refine ⟨x,xx,fun y yx => ?_⟩
    rcases o.2.2 _ _ (sub _ xx) (sub _ yx) with eq|lt|gt
    · exact .inl eq
    · exact .inr ((read _ _).mpr ⟨sub _ xx,sub _ yx,lt⟩)
    · exact (min _ gt yx).elim


-- Layer 10, SharpActualCanonicalTermTickets.lean, lines 623–718.
theorem sharp_actual_characteristic_word {D X : V.obj} (_sub : V.sub X D) :
    ∃ f, V.Map f D (sharpActualBit V) ∧
      ∀ i, V.mem i D → (V.mem i X ↔ V.app f i = V.succ V.empty) := by
  let z := V.empty
  let o := V.succ z
  let W := sharpActualBit V
  have zo : z ≠ o := (V.succ_ne z).symm
  have zw : V.mem z W := (V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inr rfl)))
  have ow : V.mem o W := (V.mem_succ _ _).mpr (.inr rfl)
  let p (i y : V.obj) := (V.mem i X ∧ y = o) ∨ (¬ V.mem i X ∧ y = z)
  obtain ⟨F,r⟩ := V.relate D W (push X (push o (V.env z)))
    (fun s => (V.mem (s 0) (s 2) ∧ s 1 = s 3) ∨ (¬ V.mem (s 0) (s 2) ∧ s 1 = s 4))
    (by int16410)
  change V.Rel D W F p at r
  obtain ⟨fm,fr⟩ := r.map (fun i _ => by
    by_cases h : V.mem i X
    · exact ⟨o,ow,.inl ⟨h,rfl⟩,fun _ _ q => q.elim And.right (fun q => (q.1 h).elim)⟩
    · exact ⟨z,zw,.inr ⟨h,rfl⟩,fun _ _ q => q.elim (fun q => (h q.1).elim) And.right⟩)
  exact ⟨F,fm,fun i di => ⟨fun xi => (fr _ di).elim And.right (fun q => (q.1 xi).elim),
    fun e => (fr _ di).elim And.left (fun q => (zo (q.2.symm.trans e)).elim)⟩⟩

theorem sharp_actual_characteristic_unique {D X f g : V.obj}
    (fm : V.Map f D (sharpActualBit V)) (gm : V.Map g D (sharpActualBit V))
    (fr : ∀ i, V.mem i D → (V.mem i X ↔ V.app f i = V.succ V.empty))
    (gr : ∀ i, V.mem i D → (V.mem i X ↔ V.app g i = V.succ V.empty)) : f = g := by
  have rest (y : V.obj) (r : V.mem y (sharpActualBit V)) (e : y ≠ V.succ V.empty) : y = V.empty := by
    rcases (V.mem_succ _ _).mp r with in'|eq
    · rcases (V.mem_succ _ _).mp in' with no|eq
      · exact (V.laws.empty_spec _ no).elim
      · exact eq
    · exact (e eq).elim
  have agree (i : V.obj) (di : V.mem i D) : V.app f i = V.app g i := by
    by_cases xi : V.mem i X
    · exact ((fr _ di).mp xi).trans ((gr _ di).mp xi).symm
    · exact (rest _ (fm.2 _ di).1 (fun e => xi ((fr _ di).mpr e))).trans
        (rest _ (gm.2 _ di).1 (fun e => xi ((gr _ di).mpr e))).symm
  exact V.laws.ext _ _ fun a => ⟨fun af => by
    obtain ⟨i,di,rfl⟩ := fm.1 _ af
    exact (agree _ di).symm ▸ (gm.2 _ di).2,
    fun ag => by
      obtain ⟨i,di,rfl⟩ := gm.1 _ ag
      exact (agree _ di) ▸ (fm.2 _ di).2⟩

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- The exact original relation restricted to its actual rectangular domains
has one internal word of internal binary words. No external finite list is
substituted, even when the domains are internally nonstandard finite. -/
theorem sharp_actual_characteristic_matrix {X Y R : V.obj} :
    ∃ C F, (∀ u, V.mem u C ↔ V.Map u Y (sharpActualBit V)) ∧ V.Map F X C ∧
      ∀ x y, V.mem x X → V.mem y Y →
        (V.atPair R x y ↔ V.app (V.app F x) y = V.succ V.empty) := by
  obtain ⟨C,c⟩ := V.map_space Y (sharpActualBit V)
  let o := V.succ V.empty
  let rr (x f : V.obj) := ∀ y, V.mem y Y → (V.atPair R x y ↔ V.atPair f y o)
  obtain ⟨F,r⟩ := V.relate X C (push Y (push R (V.env o)))
    (fun s => ∀ y, V.mem y (s 2) → (V.atPair (s 3) (s 0) y ↔ V.atPair (s 1) y (s 4)))
    (by int16410)
  change V.Rel X C F rr at r
  have total (x : V.obj) (_xX : V.mem x X) :
      ∃ f, V.mem f C ∧ rr x f ∧ ∀ g, V.mem g C → rr x g → g = f := by
    obtain ⟨Z,rz⟩ := V.cut Y (push R (V.env x)) (fun s => V.atPair (s 1) (s 2) (s 0))
      (D.atPair V 1 2 0)
    change ∀ y, V.mem y Z ↔ V.mem y Y ∧ V.atPair R x y at rz
    obtain ⟨f,fm,b⟩ := sharp_actual_characteristic_word (fun _ z => ((rz _).mp z).1)
    refine ⟨f,(c _).mpr fm,?_ ,?_⟩
    · intro y yy
      exact ⟨fun h => by
        change V.atPair f y (V.succ V.empty)
        rw [← (b y yy).mp ((rz _).mpr ⟨yy,h⟩)]
        exact (fm.2 _ yy).2,
        fun h => ((rz _).mp ((b y yy).mpr (map_at fm h))).2⟩
    · intro g gc gr
      have gm := (c _).mp gc
      exact sharp_actual_characteristic_unique gm fm (fun y yy =>
        ⟨fun h => map_at gm ((gr y yy).mp ((rz _).mp h).2),
          fun e => (rz _).mpr ⟨yy,(gr y yy).mpr (by
            change V.atPair g y (V.succ V.empty)
            rw [← e]
            exact (gm.2 _ yy).2)⟩⟩) b
  obtain ⟨fm,rows⟩ := r.map total
  refine ⟨C,F,c,fm,fun x y xx yy => ?_⟩
  have f := (c _).mp (fm.2 x xx).1
  exact ((rows x xx) y yy).trans ⟨map_at f,fun e => by
    change V.atPair (V.app F x) y (V.succ V.empty)
    rw [← e]
    exact (f.2 _ yy).2⟩

end IU13B2.Dyadic.InternalTree.Loom

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 2–335.
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpActualProductLess (V : ZFCModel.{0}) (R S p q : V.obj) : Prop :=
  ∃ a b c d, p = V.ordered a b ∧ q = V.ordered c d ∧
    (V.atPair R a c ∨ a = c ∧ V.atPair S b d)

theorem sharp_actual_product_less_def (V : ZFCModel.{0}) (R S p q : Nat) :
    V.D (fun s => sharpActualProductLess V (s R) (s S) (s p) (s q)) := by
  unfold sharpActualProductLess
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  exact (D.orderedEq V (p+4) 3 2).both ((D.orderedEq V (q+4) 1 0).both
    ((D.atPair V (R+4) 3 1).either ((D.equal V 3 1).both (D.atPair V (S+4) 2 0))))

theorem sharp_actual_ordered_product {X Y R S : V.obj}
    (rx : SharpActualSetWellorder V X R) (sy : SharpActualSetWellorder V Y S) :
    ∃ P T, V.Product X Y P ∧ SharpActualSetWellorder V P T ∧
      ∀ p q, V.atPair T p q ↔ V.mem p P ∧ V.mem q P ∧ sharpActualProductLess V R S p q := by
  obtain ⟨P,pp⟩ := V.cartesian X Y
  obtain ⟨T,rr⟩ := V.relate P P (push R (V.env S)) (fun s => sharpActualProductLess V (s 2) (s 3) (s 0) (s 1))
    (by change V.D (fun s => sharpActualProductLess V (s 5) (s 6) (s 0) (s 1));
        exact sharp_actual_product_less_def V 5 6 0 1)
  change V.Rel P P T (sharpActualProductLess V R S) at rr
  have read (p q : V.obj) : V.atPair T p q ↔ V.mem p P ∧ V.mem q P ∧ sharpActualProductLess V R S p q :=
    ⟨fun h => by
      obtain ⟨x,y,hx,hy,eq⟩ := rr.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨hx,hy,(rr.2 _ _ hx hy).mp h⟩,
      fun ⟨hx,hy,h⟩ => (rr.2 _ _ hx hy).mpr h⟩
  have cmp (a b c d : V.obj) :
      sharpActualProductLess V R S (V.ordered a b) (V.ordered c d) ↔
        V.atPair R a c ∨ a = c ∧ V.atPair S b d := by
    exact ⟨fun ⟨a',b',c',d',ab,cd,h⟩ => by
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ab
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) cd
      exact h,
      fun h => ⟨a,b,c,d,rfl,rfl,h⟩⟩
  refine ⟨P,T,pp,⟨?_,?_,?_,?_⟩,read⟩
  · intro w wp ww
    obtain ⟨a,b,ax,byY,rfl⟩ := (pp _).mp wp
    rcases (cmp a b a b).mp ((read _ _).mp ww).2.2 with h|⟨_,h⟩
    · exact rx.irrefl _ ax h
    · exact sy.irrefl _ byY h
  · intro w p q wp pp' qp wt pq
    have ep := ((read _ _).mp wt).2.2
    have eq := ((read _ _).mp pq).2.2
    obtain ⟨a,b,ax,byY,rfl⟩ := (pp _).mp wp
    obtain ⟨c,d,cx,dy,rfl⟩ := (pp _).mp pp'
    obtain ⟨e,f,ex,fy,rfl⟩ := (pp _).mp qp
    refine (read _ _).mpr ⟨wp,qp,(cmp a b e f).mpr ?_⟩
    rcases (cmp a b c d).mp ep with h|⟨h,k⟩ <;> rcases (cmp c d e f).mp eq with j|⟨j,l⟩
    · exact .inl (rx.trans _ _ _ ax cx ex h j)
    · exact .inl (j ▸ h)
    · exact .inl (h.symm ▸ j)
    · exact .inr ⟨h.trans j,sy.trans _ _ _ byY dy fy k l⟩
  · intro p q hp hq
    obtain ⟨a,b,ax,byY,rfl⟩ := (pp _).mp hp
    obtain ⟨c,d,cx,dy,rfl⟩ := (pp _).mp hq
    rcases rx.linear a c ax cx with rfl|lt|gt
    · rcases sy.linear b d byY dy with rfl|lt|gt
      · exact .inl rfl
      · exact .inr (.inl ((read _ _).mpr ⟨hp,hq,(cmp _ _ _ _).mpr (.inr ⟨rfl,lt⟩)⟩))
      · exact .inr (.inr ((read _ _).mpr ⟨hq,hp,(cmp _ _ _ _).mpr (.inr ⟨rfl,gt⟩)⟩))
    · exact .inr (.inl ((read _ _).mpr ⟨hp,hq,(cmp _ _ _ _).mpr (.inl lt)⟩))
    · exact .inr (.inr ((read _ _).mpr ⟨hq,hp,(cmp _ _ _ _).mpr (.inl gt)⟩))
  · intro Z sub hz
    obtain ⟨A,ra⟩ := V.cut X (V.env Z)
      (fun s => ∃ y p, p = V.ordered (s 0) y ∧ V.mem p (s 1))
      (D.some (D.some ((D.orderedEq V 0 2 1).both (D.atom V 0 3))))
    change ∀ a, V.mem a A ↔ V.mem a X ∧ ∃ y p, p = V.ordered a y ∧ V.mem p Z at ra
    obtain ⟨z,zz⟩ := hz
    obtain ⟨a,b,ax,byY,e⟩ := (pp _).mp (sub _ zz)
    obtain ⟨x,xa,lx⟩ := rx.least A (fun _ h => ((ra _).mp h).1) ⟨a,(ra _).mpr ⟨ax,b,z,e,zz⟩⟩
    obtain ⟨xx,y,p,px,py⟩ := (ra _).mp xa
    have yy : V.mem y Y := by
      obtain ⟨a,b,_,byY,eq⟩ := (pp _).mp (sub _ py)
      have ey := (ordered_inj (M := V) (px.symm.trans eq)).2
      exact ey.symm ▸ byY
    obtain ⟨B,rb⟩ := V.cut Y (push x (V.env Z))
      (fun s => ∃ q, q = V.ordered (s 1) (s 0) ∧ V.mem q (s 2))
      (D.some ((D.orderedEq V 0 2 1).both (D.atom V 0 3)))
    change ∀ y, V.mem y B ↔ V.mem y Y ∧ ∃ q, q = V.ordered x y ∧ V.mem q Z at rb
    obtain ⟨u,ub,lu⟩ := sy.least B (fun _ h => ((rb _).mp h).1) ⟨y,(rb _).mpr ⟨yy,p,px,py⟩⟩
    obtain ⟨_,w,wc,wz⟩ := (rb _).mp ub
    refine ⟨w,wz,fun q qz => ?_⟩
    obtain ⟨c,d,cx,dy,qcd⟩ := (pp _).mp (sub _ qz)
    have qR := lx c ((ra _).mpr ⟨cx,d,q,qcd,qz⟩)
    rcases qR with rfl|lt
    · rcases lu d ((rb _).mpr ⟨dy,q,qcd,qz⟩) with eq|lt
      · exact .inl (wc.trans (eq ▸ qcd.symm))
      · exact .inr ((read _ _).mpr ⟨sub _ wz,sub _ qz,wc.symm ▸ qcd.symm ▸
          (cmp x u x d).mpr (.inr ⟨rfl,lt⟩)⟩)
    · exact .inr ((read _ _).mpr ⟨sub _ wz,sub _ qz,wc.symm ▸ qcd.symm ▸
        (cmp x u c d).mpr (.inl lt)⟩)

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_def_ticket_rows_def (V : ZFCModel.{0}) (R t u v : Nat) :
    V.D (fun s => sharpDefTicketRows V (s R) (s t) (s u) (s v)) := by
  unfold sharpDefTicketRows
  have q : V.D (fun s => ∃ p, p = V.ordered (s t) (s u) ∧ V.atPair (s R) p (s v)) :=
    D.some ((D.orderedEq V 0 (t+1) (u+1)).both (D.atPair V (R+1) 0 (v+1)))
  exact D.congr q (fun _ => ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩)

def sharpSyntaxArrayRead (V : ZFCModel.{0}) (tag b rows array : V.obj) : Prop :=
  ∀ u v, V.mem u b → V.mem v b →
    (sharpDefTicketRows V rows tag u v ↔ ∃ w, V.atPair array u w ∧ V.atPair w v (V.succ V.empty))

theorem sharp_syntax_array_read_def (V : ZFCModel.{0}) (tag b rows array one : Nat) :
    V.D (fun s => ∀ u v, V.mem u (s b) → V.mem v (s b) →
      (sharpDefTicketRows V (s rows) (s tag) u v ↔ ∃ w, V.atPair (s array) u w ∧ V.atPair w v (s one))) := by
  apply D.every
  apply D.every
  apply D.imp (D.atom V 1 (b+2))
  apply D.imp (D.atom V 0 (b+2))
  exact (sharp_def_ticket_rows_def V (rows+2) (tag+2) 1 0).iff
    (D.some ((D.atPair V (array+3) 2 0).both (D.atPair V 0 1 (one+3))))

/-- Original rooted tag tables admit an exact canonical model-coded array.
The number of tags, the node coordinates and the operands are literal objects,
and no assumption of only externally standard finite inputs is used. -/
theorem sharp_actual_canonical_syntax_array {tags b rows : V.obj} :
    ∃ Words Matrices F,
      (∀ w, V.mem w Words ↔ V.Map w b (sharpActualBit V)) ∧
      (∀ m, V.mem m Matrices ↔ V.Map m b Words) ∧ V.Map F tags Matrices ∧
      (∀ t, V.mem t tags → sharpSyntaxArrayRead V t b rows (V.app F t)) ∧
      ∀ H, V.Map H tags Matrices →
        (∀ t, V.mem t tags → sharpSyntaxArrayRead V t b rows (V.app H t)) → H = F := by
  obtain ⟨Words,words⟩ := V.map_space b (sharpActualBit V)
  obtain ⟨Matrices,mat⟩ := V.map_space b Words
  let z := V.succ V.empty
  let e := push b (push rows (V.env z))
  have unique (t M N : V.obj) (mm : V.Map M b Words) (nn : V.Map N b Words)
      (mr : sharpSyntaxArrayRead V t b rows M) (nr : sharpSyntaxArrayRead V t b rows N) : M = N := by
    have eq (u : V.obj) (ub : V.mem u b) : V.app M u = V.app N u := by
      let m := V.app M u
      let n := V.app N u
      have mm' := (words _).mp (mm.2 _ ub).1
      have nn' := (words _).mp (nn.2 _ ub).1
      obtain ⟨X,rx⟩ := V.cut b (push rows (push t (V.env u)))
        (fun s => sharpDefTicketRows V (s 1) (s 2) (s 3) (s 0)) (sharp_def_ticket_rows_def V 1 2 3 0)
      change ∀ v, V.mem v X ↔ V.mem v b ∧ sharpDefTicketRows V rows t u v at rx
      have get (Q : V.obj) (qm : V.Map Q b Words) (qr : sharpSyntaxArrayRead V t b rows Q)
          (v : V.obj) (vb : V.mem v b) : V.mem v X ↔ V.app (V.app Q u) v = z := by
        have f := (words _).mp (qm.2 _ ub).1
        refine ⟨fun vx => ?_,fun q => (rx _).mpr ⟨vb,(qr u v ub vb).mpr
          ⟨_,(qm.2 _ ub).2,(by change V.atPair (V.app Q u) v z; rw [← q]; exact (f.2 _ vb).2)⟩⟩⟩
        obtain ⟨w,qw,wv⟩ := (qr u v ub vb).mp ((rx _).mp vx).2
        exact map_at f ((map_at qm qw).symm ▸ wv)
      exact sharp_actual_characteristic_unique mm' nn' (get _ mm mr) (get _ nn nr)
    exact V.laws.ext _ _ fun p => ⟨fun hp => by
      obtain ⟨u,ub,rfl⟩ := mm.1 _ hp
      exact (eq _ ub).symm ▸ (nn.2 _ ub).2,
      fun hp => by
        obtain ⟨u,ub,rfl⟩ := nn.1 _ hp
        exact (eq _ ub) ▸ (mm.2 _ ub).2⟩
  have one (t : V.obj) : ∃ M, V.mem M Matrices ∧ sharpSyntaxArrayRead V t b rows M := by
    obtain ⟨R,r⟩ := V.relate b b (push rows (V.env t))
      (fun s => sharpDefTicketRows V (s 2) (s 3) (s 0) (s 1))
      (by change V.D (fun s => sharpDefTicketRows V (s 5) (s 6) (s 0) (s 1));
          exact sharp_def_ticket_rows_def V 5 6 0 1)
    change V.Rel b b R (sharpDefTicketRows V rows t) at r
    obtain ⟨W,M,w,mm,mr⟩ := sharp_actual_characteristic_matrix (X := b) (Y := b) (R := R)
    have same : W = Words := V.laws.ext _ _ fun x => (w x).trans (words x).symm
    have mm' : V.Map M b Words := same ▸ mm
    refine ⟨M,(mat _).mpr mm',fun u v ub vb => ?_⟩
    have mt := (words _).mp (mm'.2 _ ub).1
    refine (r.2 _ _ ub vb).symm.trans ((mr u v ub vb).trans ?_)
    exact ⟨fun e => ⟨_,(mm'.2 _ ub).2,e ▸ (mt.2 _ vb).2⟩,
      fun ⟨w,mw,wv⟩ => map_at mt ((map_at mm' mw).symm ▸ wv)⟩
  obtain ⟨F,r⟩ := V.relate tags Matrices e
    (fun s => ∀ u v, V.mem u (s 2) → V.mem v (s 2) →
      (sharpDefTicketRows V (s 3) (s 0) u v ↔ ∃ w, V.atPair (s 1) u w ∧ V.atPair w v (s 4)))
    (by change V.D (fun s => ∀ u v, V.mem u (s 5) → V.mem v (s 5) →
      (sharpDefTicketRows V (s 6) (s 0) u v ↔ ∃ w, V.atPair (s 1) u w ∧ V.atPair w v (s 7)));
        exact sharp_syntax_array_read_def V 0 5 6 1 7)
  change V.Rel tags Matrices F (fun t M => sharpSyntaxArrayRead V t b rows M) at r
  obtain ⟨fm,fr⟩ := r.map (fun t _ => by
    obtain ⟨M,mc,mr⟩ := one t
    exact ⟨M,mc,mr,fun N nc nr => unique _ _ _ ((mat _).mp nc) ((mat _).mp mc) nr mr⟩)
  refine ⟨Words,Matrices,F,words,mat,fm,fr,fun H hm hr => ?_⟩
  have eq (t : V.obj) (tt : V.mem t tags) : V.app H t = V.app F t :=
    unique _ _ _ ((mat _).mp (hm.2 _ tt).1) ((mat _).mp (fm.2 _ tt).1) (hr _ tt) (fr _ tt)
  exact V.laws.ext _ _ fun p => ⟨fun hp => by
    obtain ⟨t,tt,rfl⟩ := hm.1 _ hp
    exact (eq _ tt).symm ▸ (fm.2 _ tt).2,
    fun hp => by
      obtain ⟨t,tt,rfl⟩ := fm.1 _ hp
      exact eq _ tt ▸ (hm.2 _ tt).2⟩

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A : V.obj}

/-- The finite scope and original parser rows are normalized to literal
binary words; numeric bound, root and finite assignment remain unchanged. -/
def sharpNormalizedDefTicket (V : ZFCModel.{0}) (b q code : V.obj) : Prop :=
  ∃ C i R r scope arr Words Matrices,
    q = sharpDefTicketObj V b C i R r ∧
    code = V.ordered i (V.ordered scope (V.ordered arr r)) ∧
    V.sub C b ∧
    (∀ p, V.mem p R → ∃ t u v, V.mem t (sharpTag V 8) ∧ V.mem u C ∧ V.mem v b ∧
      p = V.ordered (V.ordered t u) v) ∧
    V.Map scope b (sharpActualBit V) ∧
    (∀ u, V.mem u b → (V.mem u C ↔ V.app scope u = V.succ V.empty)) ∧
    (∀ w, V.mem w Words ↔ V.Map w b (sharpActualBit V)) ∧
    (∀ m, V.mem m Matrices ↔ V.Map m b Words) ∧ V.Map arr (sharpTag V 8) Matrices ∧
    ∀ t, V.mem t (sharpTag V 8) → sharpSyntaxArrayRead V t b R (V.app arr t)

theorem sharp_normalized_def_ticket_exists (T : SharpTruthFrame V U A)
    {q e k a b C i R r : V.obj}
    (shape : q = sharpDefTicketObj V b C i R r) (rep : sharpDefTicketRep T q e k a) :
    ∃ code, sharpNormalizedDefTicket V b q code := by
  have data : V.sub C b ∧
      (∀ p, V.mem p R → ∃ t u v, V.mem t (sharpTag V 8) ∧ V.mem u C ∧ V.mem v b ∧
        p = V.ordered (V.ordered t u) v) := by
    obtain ⟨d,D,j,S,s,e0,_,db,_,_,_,_,_,_,_,st⟩ := rep
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_def_ticket_fields (shape.symm.trans e0)
    exact ⟨db,st⟩
  obtain ⟨scope,sm,sr⟩ := sharp_actual_characteristic_word data.1
  obtain ⟨Words,Matrices,arr,ww,mm,am,ar,_⟩ := sharp_actual_canonical_syntax_array
    (tags := sharpTag V 8) (b := b) (rows := R)
  exact ⟨_,C,i,R,r,scope,arr,Words,Matrices,shape,rfl,data.1,data.2,sm,sr,ww,mm,am,ar⟩

theorem sharp_normalized_def_ticket_injective {b q q' code : V.obj}
    (h : sharpNormalizedDefTicket V b q code) (k : sharpNormalizedDefTicket V b q' code) : q = q' := by
  obtain ⟨C,i,R,r,s,F,W,M,q0,rfl,cb,Rb,_,sr,_,_,fm,fr⟩ := h
  obtain ⟨C',i',R',r',s',F',W',M',q1,e,cb',Rb',_,sr',_,_,fm',fr'⟩ := k
  obtain ⟨ei,e1⟩ := ordered_inj (M := V) e
  obtain ⟨es,e2⟩ := ordered_inj (M := V) e1
  obtain ⟨ef,er⟩ := ordered_inj (M := V) e2
  subst i' s' F' r'
  have sameC : C = C' := V.laws.ext _ _ fun x => ⟨fun xc =>
      (sr' _ (cb _ xc)).mpr ((sr _ (cb _ xc)).mp xc),
    fun xc => (sr _ (cb' _ xc)).mpr ((sr' _ (cb' _ xc)).mp xc)⟩
  have sameR : R = R' := V.laws.ext _ _ fun p => by
    constructor
    · intro pr
      obtain ⟨t,u,v,tt,uc,vb,rfl⟩ := Rb _ pr
      exact (fr' _ tt _ _ (cb _ uc) vb).mpr ((fr _ tt _ _ (cb _ uc) vb).mp pr)
    · intro pr
      obtain ⟨t,u,v,tt,uc,vb,rfl⟩ := Rb' _ pr
      exact (fr _ tt _ _ (cb' _ uc) vb).mpr ((fr' _ tt _ _ (cb' _ uc) vb).mp pr)
  exact q0.trans (sameC.symm ▸ sameR.symm ▸ q1.symm)

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_normalized_def_ticket_functional {b q x y : V.obj}
    (h : sharpNormalizedDefTicket V b q x) (k : sharpNormalizedDefTicket V b q y) : x = y := by
  obtain ⟨C,i,R,r,scope,F,W,M,hq,rfl,_,_,sm,sr,ww,mm,fm,fr⟩ := h
  obtain ⟨C',i',R',r',scope',F',W',M',kq,rfl,_,_,sm',sr',ww',mm',fm',fr'⟩ := k
  obtain ⟨_,ec,ei,er,ep⟩ := sharp_def_ticket_fields (hq.symm.trans kq)
  subst C' i' R' r'
  have sc : scope = scope' := sharp_actual_characteristic_unique sm sm' sr sr'
  obtain ⟨W0,M0,F0,w0,m0,_,_,all⟩ := sharp_actual_canonical_syntax_array
    (tags := sharpTag V 8) (b := b) (rows := R)
  have w0W : W0 = W := V.laws.ext _ _ fun w => (w0 w).trans (ww w).symm
  have w0W' : W0 = W' := V.laws.ext _ _ fun w => (w0 w).trans (ww' w).symm
  have m0M : M0 = M := V.laws.ext _ _ fun f => (m0 f).trans (w0W.symm ▸ (mm f).symm)
  have m0M' : M0 = M' := V.laws.ext _ _ fun f => (m0 f).trans (w0W'.symm ▸ (mm' f).symm)
  have fa := all F (m0M.symm ▸ fm) fr
  have fb := all F' (m0M'.symm ▸ fm') fr'
  rw [sc,fa.trans fb.symm]

theorem sharp_actual_injective_order_pullback {B Code R F : V.obj}
    (order : SharpActualSetWellorder V Code R)
    (fm : V.Map F B Code) (fi : V.InjOn F B) :
    ∃ S, SharpActualSetWellorder V B S ∧
      ∀ x y, V.atPair S x y ↔ V.mem x B ∧ V.mem y B ∧ V.atPair R (V.app F x) (V.app F y) := by
  obtain ⟨S,r⟩ := V.relate B B (push F (V.env R)) (fun s =>
    ∃ a b, V.atPair (s 2) (s 0) a ∧ V.atPair (s 2) (s 1) b ∧ V.atPair (s 3) a b) (by int16410)
  change V.Rel B B S (fun x y => ∃ a b, V.atPair F x a ∧ V.atPair F y b ∧ V.atPair R a b) at r
  have reads (x y : V.obj) : V.atPair S x y ↔ V.mem x B ∧ V.mem y B ∧ V.atPair R (V.app F x) (V.app F y) :=
    ⟨fun h => by
      obtain ⟨u,v,ub,vb,e⟩ := r.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      obtain ⟨a,b,ua,vb',ab⟩ := (r.2 _ _ ub vb).mp h
      exact ⟨ub,vb,(map_at fm ua).symm ▸ (map_at fm vb').symm ▸ ab⟩,
      fun ⟨xb,yb,h⟩ => (r.2 _ _ xb yb).mpr ⟨_,_,(fm.2 _ xb).2,(fm.2 _ yb).2,h⟩⟩
  refine ⟨S,⟨?_,?_,?_,?_⟩,reads⟩
  · intro x xb xx
    exact order.irrefl _ (fm.2 _ xb).1 ((reads _ _).mp xx).2.2
  · intro x y z xb yb zb xy yz
    exact (reads _ _).mpr ⟨xb,zb,order.trans _ _ _ (fm.2 _ xb).1 (fm.2 _ yb).1 (fm.2 _ zb).1
      ((reads _ _).mp xy).2.2 ((reads _ _).mp yz).2.2⟩
  · intro x y xb yb
    rcases order.linear _ _ (fm.2 _ xb).1 (fm.2 _ yb).1 with e|lt|gt
    · exact .inl (fi _ _ xb yb e)
    · exact .inr (.inl ((reads _ _).mpr ⟨xb,yb,lt⟩))
    · exact .inr (.inr ((reads _ _).mpr ⟨yb,xb,gt⟩))
  · intro X sub non
    obtain ⟨Y,yy⟩ := V.cut Code (push X (V.env F))
      (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0))
      (D.some ((D.atom V 0 2).both (D.atPair V 3 0 1)))
    change ∀ y, V.mem y Y ↔ V.mem y Code ∧ ∃ x, V.mem x X ∧ V.atPair F x y at yy
    obtain ⟨x,xx⟩ := non
    have xc := sub _ xx
    obtain ⟨m,my,min⟩ := order.least Y (fun _ h => ((yy _).mp h).1)
      ⟨_,(yy _).mpr ⟨(fm.2 _ xc).1,x,xx,(fm.2 _ xc).2⟩⟩
    obtain ⟨_,a,ax,am⟩ := (yy _).mp my
    have ab := sub _ ax
    refine ⟨a,ax,fun b bx => ?_⟩
    have bb := sub _ bx
    rcases min _ ((yy _).mpr ⟨(fm.2 _ bb).1,b,bx,(fm.2 _ bb).2⟩) with e|lt
    · exact .inl (fi _ _ ab bb ((map_at fm am).trans e))
    · exact .inr ((reads _ _).mpr ⟨ab,bb,(map_at fm am).symm ▸ lt⟩)

end IU13B2.Dyadic.InternalTree.Loom

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 367–373.
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A : V.obj}


-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 378–486.
def sharpDefTicketScopeAt (V : ZFCModel.{0}) (Omega TagBound Child Code Env U ticket e k a : V.obj) : Prop :=
  ∃ b C i R r, sharpDefTicketShapeAt V ticket b C i R r ∧
    V.mem b Omega ∧ V.sub C b ∧ V.mem i C ∧ V.mem a Env ∧
    V.Map r b U ∧ sharpAssignmentAgree V b a r ∧
    (∀ u, V.mem u C → ∃ p q, p = V.ordered e k ∧ q = V.ordered p u ∧ V.mem q Code) ∧
    (∀ t u v, V.mem u C → (sharpDefTicketRows V R t u v ↔ sharpTagAt V e t u v)) ∧
    (∀ t u v, V.mem u C → sharpDefTicketRows V R t u v →
      V.mem t TagBound ∧ V.mem v b ∧ (V.mem t Child → V.mem v C)) ∧
    (∀ q, V.mem q R → ∃ t u v p, V.mem t TagBound ∧ V.mem u C ∧ V.mem v b ∧
      p = V.ordered t u ∧ q = V.ordered p v)

theorem sharp_def_ticket_shape_at_def (V : ZFCModel.{0}) (w b C i R r : Nat) :
    V.D (fun s => sharpDefTicketShapeAt V (s w) (s b) (s C) (s i) (s R) (s r)) := by
  unfold sharpDefTicketShapeAt
  repeat first | apply D.some | apply D.both | apply D.orderedEq

theorem sharp_def_ticket_scope_at_def (V : ZFCModel.{0})
    (om tg ch code env u ticket e k a : Nat) :
    V.D (fun s => sharpDefTicketScopeAt V (s om) (s tg) (s ch) (s code) (s env)
      (s u) (s ticket) (s e) (s k) (s a)) := by
  unfold sharpDefTicketScopeAt sharpTagAt Sets.sub
  repeat first
    | apply sharp_def_ticket_shape_at_def
    | apply sharp_def_ticket_rows_def
    | apply sharp_assignment_agree_def
    | apply D.graph
    | apply D.orderedEq
    | apply D.atom
    | apply D.atPair
    | apply D.both
    | apply D.iff
    | apply D.imp
    | apply D.some
    | apply D.every

theorem sharp_def_ticket_scope_at_exact (T : SharpTruthFrame V U A)
    (ticket e k a : V.obj) :
    sharpDefTicketScopeAt V V.omega (sharpTag V 8) (sharpChildrenTags V) T.C T.E U ticket e k a ↔
      sharpDefTicketRep T ticket e k a := by
  have shape (w b C i R r : V.obj) : sharpDefTicketShapeAt V w b C i R r ↔
      w = sharpDefTicketObj V b C i R r :=
    ⟨fun ⟨p,q,d,ed,eq,ep,h⟩ => by simpa only [ep,eq,ed,sharpDefTicketObj] using h,fun h => ⟨_,_,_,rfl,rfl,rfl,h⟩⟩
  unfold sharpDefTicketScopeAt sharpDefTicketRep
  refine exists_congr fun b => exists_congr fun C => exists_congr fun i =>
    exists_congr fun R => exists_congr fun r =>
    and_congr (shape _ _ _ _ _ _) ?_
  repeat apply and_congr Iff.rfl
  refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  · exact forall_congr' fun u => imp_congr_right fun _ =>
      ⟨fun ⟨p,q,ep,eq,qC⟩ => ep ▸ (eq ▸ qC),fun h => ⟨_,_,rfl,rfl,h⟩⟩
  · exact forall_congr' fun q => imp_congr_right fun _ =>
      ⟨fun ⟨t,u,v,p,tt,uc,vb,ep,eq⟩ => ⟨t,u,v,tt,uc,vb,ep ▸ eq⟩,
        fun ⟨t,u,v,tt,uc,vb,eq⟩ => ⟨t,u,v,_,tt,uc,vb,rfl,eq⟩⟩

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A : V.obj}

def sharpDefTicketValueAt (V : ZFCModel.{0})
    (Omega Empty TagBound Child Code Env Truth U ticket X : V.obj) : Prop :=
  ∃ b C i R r e k a p c, sharpDefTicketShapeAt V ticket b C i R r ∧
    sharpDefTicketScopeAt V Omega TagBound Child Code Env U ticket e k a ∧
    p = V.ordered e k ∧ c = V.ordered p i ∧
    ∀ y, V.mem y X ↔ V.mem y U ∧
      ∃ t z, V.mem t Env ∧ sharpAssignmentPushAt V Omega Empty a t y ∧
        z = V.ordered c t ∧ V.mem z Truth

theorem sharp_def_ticket_value_at_def (V : ZFCModel.{0})
    (om em tg ch co en ts u tk x : Nat) :
    V.D (fun s => sharpDefTicketValueAt V (s om) (s em) (s tg) (s ch) (s co) (s en)
      (s ts) (s u) (s tk) (s x)) := by
  unfold sharpDefTicketValueAt sharpAssignmentPushAt
  repeat first
    | apply sharp_def_ticket_shape_at_def
    | apply sharp_def_ticket_scope_at_def
    | apply D.orderedEq
    | apply D.atom
    | apply D.atPair
    | apply D.succEq
    | apply D.both
    | apply D.iff
    | apply D.imp
    | apply D.some
    | apply D.every

theorem sharp_def_ticket_value_at_exact (T : SharpTruthFrame V U A)
    (ticket X : V.obj) :
    sharpDefTicketValueAt V V.omega V.empty (sharpTag V 8) (sharpChildrenTags V) T.C T.E T.S U ticket X ↔
      sharpDefTicketValue T ticket X := by
  constructor
  · rintro ⟨b,C,i,R,r,e,k,a,p,c,rs,rc,rfl,rfl,body⟩
    obtain ⟨p,q,d,rfl,rfl,rfl,e0⟩ := rs
    refine ⟨b,C,i,R,r,e,k,a,e0,(sharp_def_ticket_scope_at_exact T _ _ _ _).mp rc,fun y => ?_⟩
    exact (body y).trans (and_congr_right fun _ => exists_congr fun t => ⟨
      fun ⟨z,te,up,ez,zs⟩ => ⟨te,up,ez ▸ zs⟩,
      fun ⟨te,up,zs⟩ => ⟨_,te,up,rfl,zs⟩⟩)
  · rintro ⟨b,C,i,R,r,e,k,a,e0,rc,body⟩
    refine ⟨b,C,i,R,r,e,k,a,_,_,⟨_,_,_,rfl,rfl,rfl,e0⟩,
      (sharp_def_ticket_scope_at_exact T _ _ _ _).mpr rc,rfl,rfl,fun y => ?_⟩
    exact (body y).trans (and_congr_right fun _ => exists_congr fun t => ⟨
      fun ⟨te,up,zs⟩ => ⟨_,te,up,rfl,zs⟩,
      fun ⟨z,te,up,ez,zs⟩ => ⟨te,up,ez ▸ zs⟩⟩)

end IU13B2.Dyadic.InternalTree.Loom

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 558–564.
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}


-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 579–629.
theorem sharp_normalized_def_ticket_at_def (V : ZFCModel.{0}) (tag bit one b q code : Nat) :
    V.D (fun s => sharpNormalizedDefTicketAt V (s tag) (s bit) (s one) (s b) (s q) (s code)) := by
  unfold sharpNormalizedDefTicketAt Sets.sub
  repeat first
    | apply sharp_def_ticket_shape_at_def
    | apply sharp_def_ticket_rows_def
    | apply D.graph
    | apply D.orderedEq
    | apply D.atom
    | apply D.atPair
    | apply D.both
    | apply D.iff
    | apply D.imp
    | apply D.some
    | apply D.every

theorem sharp_normalized_def_ticket_at_exact (b q code : V.obj) :
    sharpNormalizedDefTicketAt V (sharpTag V 8) (sharpActualBit V) (V.succ V.empty) b q code ↔
      sharpNormalizedDefTicket V b q code := by
  constructor
  · rintro ⟨C,i,R,r,scope,arr,Words,Matrices,p,w,shape,rfl,rfl,e,cb,typed,sm,sr,ww,mm,am,ar⟩
    obtain ⟨p,q,d,rfl,rfl,rfl,h⟩ := shape
    refine ⟨C,i,R,r,scope,arr,Words,Matrices,h,e,cb,?_,sm,?_,ww,mm,am,?_⟩
    · intro g gr
      obtain ⟨t,u,v,p,tt,uc,vb,rfl,gp⟩ := typed g gr
      exact ⟨t,u,v,tt,uc,vb,gp⟩
    · intro i ib
      exact (sr _ ib).trans ⟨map_at sm,fun e => e ▸ (sm.2 _ ib).2⟩
    · intro t tt u v ub vb
      exact (ar t tt u v ub vb).trans ⟨fun ⟨x,y,tx,uy,yv⟩ => ⟨y,(map_at am tx).symm ▸ uy,yv⟩,
        fun ⟨y,uy,yv⟩ => ⟨_,y,(am.2 _ tt).2,uy,yv⟩⟩
  · rintro ⟨C,i,R,r,scope,arr,Words,Matrices,h,e,cb,typed,sm,sr,ww,mm,am,ar⟩
    refine ⟨C,i,R,r,scope,arr,Words,Matrices,_,_,⟨_,_,_,rfl,rfl,rfl,h⟩,rfl,rfl,e,cb,?_,sm,?_,ww,mm,am,?_⟩
    · intro q qr
      obtain ⟨t,u,v,tt,uc,vb,eq⟩ := typed _ qr
      exact ⟨t,u,v,_,tt,uc,vb,rfl,eq⟩
    · intro i ib
      exact (sr _ ib).trans ⟨fun e => e ▸ (sm.2 _ ib).2,map_at sm⟩
    · intro t tt u v ub vb
      exact ((ar t tt) u v ub vb).trans ⟨fun ⟨y,uy,yv⟩ => ⟨_,y,(am.2 _ tt).2,uy,yv⟩,
        fun ⟨x,y,tx,uy,yv⟩ => ⟨y,(map_at am tx).symm ▸ uy,yv⟩⟩

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}


-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 635–645.
theorem sharp_internal_lex_by_def (V : ZFCModel.{0}) (n f g : Nat)
    (rel : (Nat → V.obj) → V.obj → V.obj → Prop)
    (d : V.D (fun s => rel (fun i => s (i+3)) (s 1) (s 0))) :
    V.D (fun s => sharpInternalLexBy V (s n) (rel s) (s f) (s g)) := by
  unfold sharpInternalLexBy
  apply D.some
  apply D.some
  apply D.some
  exact (D.atom V 2 (n+3)).both ((sharp_assignment_agree_def V 2 (f+3) (g+3)).both
    ((D.atPair V (f+3) 2 1).both ((D.atPair V (g+3) 2 0).both d)))


-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 674–719.
theorem sharp_ticket_scope_less_def (V : ZFCModel.{0}) (b f g : Nat) :
    V.D (fun s => sharpTicketScopeLess V (s b) (s f) (s g)) :=
  sharp_internal_lex_by_def V b f g (fun _ => V.mem) (D.atom V 1 0)

theorem sharp_ticket_matrix_less_def (V : ZFCModel.{0}) (b f g : Nat) :
    V.D (fun s => sharpTicketMatrixLess V (s b) (s f) (s g)) :=
  sharp_internal_lex_by_def V b f g (fun s => sharpTicketScopeLess V (s b))
    (sharp_ticket_scope_less_def V (b+3) 1 0)

theorem sharp_ticket_syntax_less_def (V : ZFCModel.{0}) (tags b f g : Nat) :
    V.D (fun s => sharpTicketSyntaxLess V (s tags) (s b) (s f) (s g)) :=
  sharp_internal_lex_by_def V tags f g (fun s => sharpTicketMatrixLess V (s b))
    (sharp_ticket_matrix_less_def V (b+3) 1 0)

theorem sharp_ticket_code_less_def (V : ZFCModel.{0}) (tag b R x y : Nat) :
    V.D (fun s => sharpTicketCodeLess V (s tag) (s b) (s R) (s x) (s y)) := by
  unfold sharpTicketCodeLess
  repeat first
    | apply sharp_ticket_scope_less_def
    | apply sharp_ticket_syntax_less_def
    | apply sharp_internal_lex_def
    | apply D.some
    | apply D.both
    | apply D.either
    | apply D.orderedEq
    | apply D.atom
    | apply D.equal

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_actual_ordered_product_read {R S a b c d : V.obj} :
    sharpActualProductLess V R S (V.ordered a b) (V.ordered c d) ↔
      V.atPair R a c ∨ a = c ∧ V.atPair S b d := by
  exact ⟨fun ⟨a',b',c',d',ab,cd,h⟩ => by
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ab
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) cd
    exact h,
    fun h => ⟨a,b,c,d,rfl,rfl,h⟩⟩


-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 740–958.
end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A : V.obj}

theorem sharp_actual_fixed_bound_ticket_wellorder (T : SharpTruthFrame V U A)
    {R B b : V.obj} (uWell : SharpActualSetWellorder V U R) (bw : V.mem b V.omega)
    (good : ∀ q, V.mem q B → ∃ C i G r e k a,
      q = sharpDefTicketObj V b C i G r ∧ sharpDefTicketRep T q e k a) :
    ∃ S Code Order norm, SharpActualSetWellorder V B S ∧ SharpActualSetWellorder V Code Order ∧
      V.Map norm B Code ∧ V.InjOn norm B ∧
      (∀ q, V.mem q B → sharpNormalizedDefTicket V b q (V.app norm q)) ∧
      ∀ q w, V.atPair S q w ↔ V.mem q B ∧ V.mem w B ∧ sharpTicketCodeLess V (sharpTag V 8) b R
        (V.app norm q) (V.app norm w) := by
  let tags := sharpTag V 8
  let bit := sharpActualBit V
  let one := V.succ V.empty
  have tagw : V.mem tags V.omega := emCompiler_sharp_tag_natural V 8
  have bOrd : V.Ordinal b := ord_mem V.omega_ord bw
  have bitOrd : V.Ordinal bit := ord_mem V.omega_ord (emCompiler_sharp_tag_natural V 2)
  obtain ⟨bitR,bitWell,bitRead⟩ := sharp_actual_ordinal_wellorder bitOrd
  obtain ⟨Words,wr,word,wordWell,wordRead⟩ := sharp_actual_finite_lex_order bitWell bw
  obtain ⟨Matrices,mr,mat,matWell,matRead⟩ := sharp_actual_finite_lex_order wordWell bw
  obtain ⟨Arrays,ar,arr,arrWell,arrRead⟩ := sharp_actual_finite_lex_order matWell tagw
  obtain ⟨Prefixes,pr,pref,prefWell,prefRead⟩ := sharp_actual_finite_lex_order uWell bw
  obtain ⟨Root,rootWell,rootRead⟩ := sharp_actual_ordinal_wellorder bOrd
  obtain ⟨Pair,pairOrder,pair,pairWell,pairRead⟩ := sharp_actual_ordered_product arrWell prefWell
  obtain ⟨Joined,joinedOrder,joined,joinedWell,joinedRead⟩ := sharp_actual_ordered_product wordWell pairWell
  obtain ⟨Code,Order,code,codeWell,codeRead⟩ := sharp_actual_ordered_product rootWell joinedWell
  have inCode (q w : V.obj) (qb : V.mem q B) (norm : sharpNormalizedDefTicket V b q w) :
      V.mem w Code := by
    obtain ⟨C,i,G,r,scope,m,Words',Matrices',shape,rfl,cb,_,sm,_,ww,mm,am,_⟩ := norm
    obtain ⟨C',i',G',r',e,k,a,orig,rep⟩ := good q qb
    obtain ⟨_,ec,ei,eg,er⟩ := sharp_def_ticket_fields (orig.symm.trans shape)
    subst C' i' G' r'
    obtain ⟨b',C',j,G',w',eq,_,_,hi,_,rm,_,_,_,_,_⟩ := rep
    obtain ⟨eb,ec,ej,eg,ew⟩ := sharp_def_ticket_fields (orig.symm.trans eq)
    subst b' C' j G' w'
    have sameW : Words' = Words := V.laws.ext _ _ fun p => (ww p).trans (word p).symm
    have sameM : Matrices' = Matrices := V.laws.ext _ _ fun p =>
      (mm p).trans (sameW.symm ▸ (mat p).symm)
    have pa := (pair _).mpr ⟨m,r,(arr m).mpr (sameM ▸ am),(pref r).mpr rm,rfl⟩
    have jn := (joined _).mpr ⟨scope,_,(word _).mpr sm,pa,rfl⟩
    exact (code _).mpr ⟨i,_,cb i hi,jn,rfl⟩
  let env := push tags (push bit (push one (V.env b)))
  obtain ⟨F,f⟩ := V.relate B Code env
    (fun w => sharpNormalizedDefTicketAt V (w 2) (w 3) (w 4) (w 5) (w 0) (w 1))
    (by change V.D (fun w => sharpNormalizedDefTicketAt V (w 5) (w 6) (w 7) (w 8) (w 0) (w 1));
        exact sharp_normalized_def_ticket_at_def V 5 6 7 8 0 1)
  have f' : V.Rel B Code F (sharpNormalizedDefTicket V b) := by
    refine ⟨f.1,fun q w qb wc => (f.2 _ _ qb wc).trans ?_⟩
    exact sharp_normalized_def_ticket_at_exact b q w
  obtain ⟨fm,fr⟩ := f'.map (fun q qb => by
    obtain ⟨C,i,G,r,e,k,a,shape,rep⟩ := good q qb
    obtain ⟨w,c⟩ := sharp_normalized_def_ticket_exists T shape rep
    exact ⟨w,inCode q w qb c,c,fun _ _ d => sharp_normalized_def_ticket_functional d c⟩)
  have fi : V.InjOn F B := by
    intro x y xb yb e
    exact sharp_normalized_def_ticket_injective (fr _ xb) (e.symm ▸ fr _ yb)
  obtain ⟨S,well,read⟩ := sharp_actual_injective_order_pullback codeWell fm fi
  have scope_cmp (x y : V.obj) (xw : V.mem x Words) (yw : V.mem y Words) :
      V.atPair wr x y ↔ sharpTicketScopeLess V b x y := by
    refine ⟨fun h => ?_,fun h => ?_⟩
    · exact (sharp_internal_lex_by_congr ((word x).mp xw) ((word y).mp yw)
        (fun x y xb yb => ⟨fun z => ((bitRead _ _).mp z).2.2,
          fun z => (bitRead _ _).mpr ⟨xb,yb,z⟩⟩)).mp ((wordRead _ _).mp h).2.2
    · refine (wordRead _ _).mpr ⟨xw,yw,?_⟩
      exact (sharp_internal_lex_by_congr ((word x).mp xw) ((word y).mp yw)
        (fun x y xb yb => ⟨fun z => ((bitRead _ _).mp z).2.2,
          fun z => (bitRead _ _).mpr ⟨xb,yb,z⟩⟩)).mpr h
  have matrix_cmp (x y : V.obj) (xm : V.mem x Matrices) (ym : V.mem y Matrices) :
      V.atPair mr x y ↔ sharpTicketMatrixLess V b x y :=
    ⟨fun h => (sharp_internal_lex_by_congr ((mat x).mp xm) ((mat y).mp ym) scope_cmp).mp
        ((matRead _ _).mp h).2.2,
      fun h => (matRead _ _).mpr ⟨xm,ym,
        (sharp_internal_lex_by_congr ((mat x).mp xm) ((mat y).mp ym) scope_cmp).mpr h⟩⟩
  have array_cmp (x y : V.obj) (xa : V.mem x Arrays) (ya : V.mem y Arrays) :
      V.atPair ar x y ↔ sharpTicketSyntaxLess V tags b x y :=
    ⟨fun h => (sharp_internal_lex_by_congr ((arr x).mp xa) ((arr y).mp ya) matrix_cmp).mp
        ((arrRead _ _).mp h).2.2,
      fun h => (arrRead _ _).mpr ⟨xa,ya,
        (sharp_internal_lex_by_congr ((arr x).mp xa) ((arr y).mp ya) matrix_cmp).mpr h⟩⟩
  have cmp (x y : V.obj) (xc : V.mem x Code) (yc : V.mem y Code) :
      V.atPair Order x y ↔ sharpTicketCodeLess V tags b R x y := by
    obtain ⟨i,u,ib,uj,rfl⟩ := (code _).mp xc
    obtain ⟨j,v,jb,vj,rfl⟩ := (code _).mp yc
    obtain ⟨s,p,sw,pp,rfl⟩ := (joined _).mp uj
    obtain ⟨t,q,tw,qp,rfl⟩ := (joined _).mp vj
    obtain ⟨a,e,aa,ep,rfl⟩ := (pair _).mp pp
    obtain ⟨h,f,ha,fp,rfl⟩ := (pair _).mp qp
    have c0 : V.atPair Order (V.ordered i (V.ordered s (V.ordered a e)))
        (V.ordered j (V.ordered t (V.ordered h f))) ↔
        sharpActualProductLess V Root joinedOrder (V.ordered i (V.ordered s (V.ordered a e)))
          (V.ordered j (V.ordered t (V.ordered h f))) :=
      ⟨fun x => ((codeRead _ _).mp x).2.2,fun x => (codeRead _ _).mpr ⟨xc,yc,x⟩⟩
    have c1 : V.atPair joinedOrder (V.ordered s (V.ordered a e)) (V.ordered t (V.ordered h f)) ↔
        sharpActualProductLess V wr pairOrder (V.ordered s (V.ordered a e)) (V.ordered t (V.ordered h f)) :=
      ⟨fun x => ((joinedRead _ _).mp x).2.2,fun x => (joinedRead _ _).mpr ⟨uj,vj,x⟩⟩
    have c2 : V.atPair pairOrder (V.ordered a e) (V.ordered h f) ↔
        sharpActualProductLess V ar pr (V.ordered a e) (V.ordered h f) :=
      ⟨fun x => ((pairRead _ _).mp x).2.2,fun x => (pairRead _ _).mpr ⟨pp,qp,x⟩⟩
    have p0 : V.atPair Root i j ↔ V.mem i j :=
      ⟨fun h => ((rootRead _ _).mp h).2.2,fun h => (rootRead _ _).mpr ⟨ib,jb,h⟩⟩
    have p1 : V.atPair pr e f ↔ sharpInternalLex V R b e f :=
      ⟨fun h => ((prefRead _ _).mp h).2.2,fun h => (prefRead _ _).mpr ⟨ep,fp,h⟩⟩
    have h2 := c2.trans (sharp_actual_ordered_product_read.trans
      (or_congr (array_cmp _ _ aa ha) (and_congr Iff.rfl p1)))
    have h1 := c1.trans (sharp_actual_ordered_product_read.trans
      (or_congr (scope_cmp _ _ sw tw) (and_congr Iff.rfl h2)))
    have h0 := c0.trans (sharp_actual_ordered_product_read.trans (or_congr p0 (and_congr Iff.rfl h1)))
    exact h0.trans sharp_ticket_code_less_read.symm
  exact ⟨S,Code,Order,F,well,codeWell,fm,fi,fr,fun q w =>
    (read _ _).trans (and_congr_right fun qb => and_congr_right fun wb =>
      cmp _ _ (fm.2 _ qb).1 (fm.2 _ wb).1)⟩

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_actual_ordinal_fibres_wellorder {B a K R : V.obj} (oa : V.Ordinal a)
    (km : V.Map K B a)
    (localOrder : ∀ i F, V.mem i a →
      (∀ x, V.mem x F ↔ V.mem x B ∧ V.atPair K x i) → SharpActualSetWellorder V F R) :
    ∃ S, SharpActualSetWellorder V B S ∧
      ∀ x y, V.atPair S x y ↔ V.mem x B ∧ V.mem y B ∧
        (V.mem (V.app K x) (V.app K y) ∨ V.app K x = V.app K y ∧ V.atPair R x y) := by
  let d (x y : V.obj) := ∃ i j, V.atPair K x i ∧ V.atPair K y j ∧ (V.mem i j ∨ i = j ∧ V.atPair R x y)
  obtain ⟨S,s⟩ := V.relate B B (push K (V.env R)) (fun w =>
    ∃ i j, V.atPair (w 2) (w 0) i ∧ V.atPair (w 2) (w 1) j ∧
      (V.mem i j ∨ i = j ∧ V.atPair (w 3) (w 0) (w 1))) (by int16410)
  change V.Rel B B S d at s
  have read (x y : V.obj) : V.atPair S x y ↔ V.mem x B ∧ V.mem y B ∧
      (V.mem (V.app K x) (V.app K y) ∨ V.app K x = V.app K y ∧ V.atPair R x y) := by
    constructor
    · intro h
      obtain ⟨u,v,ub,vb,e⟩ := s.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      obtain ⟨i,j,xi,yj,ij⟩ := (s.2 _ _ ub vb).mp h
      exact ⟨ub,vb,(map_at km xi).symm ▸ (map_at km yj).symm ▸ ij⟩
    · rintro ⟨xb,yb,h⟩
      exact (s.2 _ _ xb yb).mpr ⟨_,_,(km.2 _ xb).2,(km.2 _ yb).2,h⟩
  have fiber (i : V.obj) (ia : V.mem i a) :
      ∃ F, (∀ x, V.mem x F ↔ V.mem x B ∧ V.atPair K x i) ∧ SharpActualSetWellorder V F R := by
    obtain ⟨F,f⟩ := V.cut B (push K (V.env i)) (fun w => V.atPair (w 1) (w 0) (w 2)) (D.atPair V 1 0 2)
    exact ⟨F,f,localOrder _ _ ia f⟩
  refine ⟨S,⟨?_,?_,?_,?_⟩,read⟩
  · intro x xb e
    rcases ((read _ _).mp e).2.2 with refl|⟨_,refl⟩
    · exact IU16410.not_self V _ refl
    · obtain ⟨F,f,h⟩ := fiber _ (km.2 _ xb).1
      exact h.irrefl _ ((f _).mpr ⟨xb,(km.2 _ xb).2⟩) refl
  · intro x y z xb yb zb xy yz
    have hx := (km.2 x xb).2
    have hy := (km.2 y yb).2
    have hz := (km.2 z zb).2
    refine (read _ _).mpr ⟨xb,zb,?_⟩
    rcases ((read _ _).mp xy).2.2 with a|⟨a,p⟩ <;> rcases ((read _ _).mp yz).2.2 with b|⟨b,q⟩
    · exact .inl ((ord_mem oa (km.2 _ zb).1).1 _ b _ a)
    · exact .inl (b ▸ a)
    · exact .inl (a.symm ▸ b)
    · obtain ⟨F,f,h⟩ := fiber _ (km.2 _ xb).1
      exact .inr ⟨a.trans b,h.trans _ _ _ ((f _).mpr ⟨xb,hx⟩)
        ((f _).mpr ⟨yb,a.symm ▸ hy⟩) ((f _).mpr ⟨zb,(a.trans b).symm ▸ hz⟩) p q⟩
  · intro x y xb yb
    rcases oa.2.2 _ _ (km.2 _ xb).1 (km.2 _ yb).1 with eq|lt|gt
    · obtain ⟨F,f,h⟩ := fiber _ (km.2 _ xb).1
      rcases h.linear x y ((f _).mpr ⟨xb,(km.2 _ xb).2⟩) ((f _).mpr ⟨yb,eq.symm ▸ (km.2 _ yb).2⟩)
        with e|e|e
      · exact .inl e
      · exact .inr (.inl ((read _ _).mpr ⟨xb,yb,.inr ⟨eq,e⟩⟩))
      · exact .inr (.inr ((read _ _).mpr ⟨yb,xb,.inr ⟨eq.symm,e⟩⟩))
    · exact .inr (.inl ((read _ _).mpr ⟨xb,yb,.inl lt⟩))
    · exact .inr (.inr ((read _ _).mpr ⟨yb,xb,.inl gt⟩))
  · intro X sub ex
    obtain ⟨I,ri⟩ := V.cut a (push X (V.env K))
      (fun w => ∃ x, V.mem x (w 1) ∧ V.atPair (w 2) x (w 0))
      (D.some ((D.atom V 0 2).both (D.atPair V 3 0 1)))
    change ∀ i, V.mem i I ↔ V.mem i a ∧ ∃ x, V.mem x X ∧ V.atPair K x i at ri
    obtain ⟨x,xx⟩ := ex
    have xb := sub _ xx
    obtain ⟨i,ii,min⟩ := V.laws.foundation I (nonempty_set ((ri _).mpr ⟨(km.2 _ xb).1,x,xx,(km.2 _ xb).2⟩))
    obtain ⟨ia,y,yx,yi⟩ := (ri _).mp ii
    obtain ⟨F,f,lf⟩ := fiber _ ia
    obtain ⟨Y,yr⟩ := V.cut F (V.env X) (fun s => V.mem (s 0) (s 1)) (D.atom V 0 1)
    change ∀ y, V.mem y Y ↔ V.mem y F ∧ V.mem y X at yr
    obtain ⟨z,zy,least⟩ := lf.least Y (fun _ h => ((yr _).mp h).1)
      ⟨y,(yr _).mpr ⟨(f _).mpr ⟨sub _ yx,yi⟩,yx⟩⟩
    obtain ⟨zf,zx⟩ := (yr _).mp zy
    obtain ⟨zb,zi⟩ := (f _).mp zf
    have ze := map_at km zi
    refine ⟨z,zx,fun w wx => ?_⟩
    have wb := sub _ wx
    have wa := (km.2 _ wb).1
    rcases oa.2.2 _ _ ia wa with eq|lt|gt
    · have wy := (yr _).mpr ⟨(f _).mpr ⟨wb,eq.symm ▸ (km.2 _ wb).2⟩,wx⟩
      rcases least w wy with e|e
      · exact .inl e
      · exact .inr ((read _ _).mpr ⟨zb,wb,.inr ⟨ze.trans eq,e⟩⟩)
    · exact .inr ((read _ _).mpr ⟨zb,wb,.inl (ze.symm ▸ lt)⟩)
    · exact (min _ gt ((ri _).mpr ⟨wa,w,wx,(km.2 _ wb).2⟩)).elim

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A W : V.obj}


-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 962–968.
theorem sharp_def_ticket_bound_def (V : ZFCModel.{0}) (q b : Nat) :
    V.D (fun s => sharpDefTicketBound V (s q) (s b)) := by
  have d : V.D (fun s => ∃ C i R r, sharpDefTicketShapeAt V (s q) (s b) C i R r) :=
    D.some (D.some (D.some (D.some (sharp_def_ticket_shape_at_def V (q+4) (b+4) 3 2 1 0))))
  exact D.congr d (fun _ => ⟨fun ⟨C,i,R,r,p,q,d,ed,eq,ep,h⟩ => ⟨C,i,R,r,by simpa only [ep,eq,ed,sharpDefTicketObj] using h⟩,
    fun ⟨C,i,R,r,h⟩ => ⟨C,i,R,r,_,_,_,rfl,rfl,rfl,h⟩⟩)


-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 974–1063.
theorem sharp_ticket_same_bound_less_def (V : ZFCModel.{0}) (tags bit one Bound R x y : Nat) :
    V.D (fun s => sharpTicketSameBoundLess V (s tags) (s bit) (s one) (s Bound) (s R) (s x) (s y)) := by
  unfold sharpTicketSameBoundLess
  repeat first
    | apply sharp_normalized_def_ticket_at_def
    | apply sharp_ticket_code_less_def
    | apply D.some
    | apply D.both
    | apply D.atPair

theorem sharp_actual_def_ticket_order (T : SharpTruthFrame V U A) {R B : V.obj}
    (wo : SharpActualSetWellorder V U R)
    (bank : ∀ q, V.mem q B → ∃ X, sharpDefTicketValue T q X) :
    ∃ Bound Local S, V.Map Bound B V.omega ∧ SharpActualSetWellorder V B S ∧
      (∀ q b, V.atPair Bound q b ↔ V.mem q B ∧ V.mem b V.omega ∧ sharpDefTicketBound V q b) ∧
      (∀ x y, V.atPair Local x y ↔ V.mem x B ∧ V.mem y B ∧ sharpTicketSameBoundLess V
        (sharpTag V 8) (sharpActualBit V) (V.succ V.empty) Bound R x y) ∧
      ∀ x y, V.atPair S x y ↔ V.mem x B ∧ V.mem y B ∧
        (V.mem (V.app Bound x) (V.app Bound y) ∨
          V.app Bound x = V.app Bound y ∧ V.atPair Local x y) := by
  obtain ⟨Bound,r⟩ := V.relate B V.omega (V.env B)
    (fun s => sharpDefTicketBound V (s 0) (s 1)) (sharp_def_ticket_bound_def V 0 1)
  change V.Rel B V.omega Bound (sharpDefTicketBound V) at r
  obtain ⟨bm,bmr⟩ := r.map (fun q qb => by
    obtain ⟨X,b,C,i,R,r,e,k,a,eq,rep,_⟩ := bank q qb
    obtain ⟨b',C',i',R',r',eq',bw,_,_,_,_,_,_,_,_,_⟩ := rep
    have eb := (sharp_def_ticket_fields (eq.symm.trans eq')).1
    refine ⟨b,eb.symm ▸ bw,⟨C,i,R,r,eq⟩,?_⟩
    rintro y yw ⟨C',i',G',f',e'⟩
    exact (sharp_def_ticket_fields (e'.symm.trans eq)).1)
  have bRead (q b : V.obj) : V.atPair Bound q b ↔ V.mem q B ∧ V.mem b V.omega ∧ sharpDefTicketBound V q b :=
    ⟨fun h => by
      have h' := pair_domain bm h
      exact ⟨h'.1,h'.2,(r.2 _ _ h'.1 h'.2).mp h⟩,
      fun ⟨qb,bw,h⟩ => (r.2 _ _ qb bw).mpr h⟩
  let tags := sharpTag V 8
  let bit := sharpActualBit V
  let z := V.succ V.empty
  let ps := push tags (push bit (push z (push Bound (V.env R))))
  obtain ⟨L,l⟩ := V.relate B B ps
    (fun s => sharpTicketSameBoundLess V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by
      change V.D (fun s => sharpTicketSameBoundLess V (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
      exact sharp_ticket_same_bound_less_def V 5 6 7 8 9 0 1)
  change V.Rel B B L (sharpTicketSameBoundLess V tags bit z Bound R) at l
  have lRead (x y : V.obj) : V.atPair L x y ↔ V.mem x B ∧ V.mem y B ∧
      sharpTicketSameBoundLess V tags bit z Bound R x y :=
    ⟨fun h => by
      obtain ⟨a,b,ab,bb,e⟩ := l.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact ⟨ab,bb,(l.2 _ _ ab bb).mp h⟩,
      fun ⟨xb,yb,h⟩ => (l.2 _ _ xb yb).mpr h⟩
  have localOrder (b Y : V.obj) (bw : V.mem b V.omega)
      (yr : ∀ q, V.mem q Y ↔ V.mem q B ∧ V.atPair Bound q b) : SharpActualSetWellorder V Y L := by
    have hh (q : V.obj) (qy : V.mem q Y) : ∃ C i G r e k a,
        q = sharpDefTicketObj V b C i G r ∧ sharpDefTicketRep T q e k a := by
      obtain ⟨qb,qr⟩ := (yr _).mp qy
      obtain ⟨X,b',C,i,G,r,e,k,a,shape,rep,_⟩ := bank q qb
      obtain ⟨C',i',G',r',shape'⟩ := ((bRead _ _).mp qr).2.2
      have eb := (sharp_def_ticket_fields (shape.symm.trans shape')).1
      exact ⟨C,i,G,r,e,k,a,by rw [← eb]; exact shape,rep⟩
    obtain ⟨D,C,Q,N,dy,_,nm,_,nr,nread⟩ := sharp_actual_fixed_bound_ticket_wellorder T wo bw hh
    have co (x y : V.obj) (xy : V.mem x Y) (yy : V.mem y Y) : V.atPair L x y ↔ V.atPair D x y := by
      obtain ⟨xb,xb'⟩ := (yr _).mp xy
      obtain ⟨yb,yb'⟩ := (yr _).mp yy
      refine ⟨fun h => ?_,fun h => ?_⟩
      · obtain ⟨b',u,v,xq,yq,un,vn,co⟩ := ((lRead _ _).mp h).2.2
        have e := (map_at bm xq).symm.trans (map_at bm xb')
        subst b'
        have lu := sharp_normalized_def_ticket_functional
          ((sharp_normalized_def_ticket_at_exact _ _ _).mp un) (nr x xy)
        have lv := sharp_normalized_def_ticket_functional
          ((sharp_normalized_def_ticket_at_exact _ _ _).mp vn) (nr y yy)
        exact (nread _ _).mpr ⟨xy,yy,lu ▸ lv ▸ co⟩
      · exact (lRead _ _).mpr ⟨xb,yb,b,_,_,xb',yb',
          (sharp_normalized_def_ticket_at_exact _ _ _).mpr (nr x xy),
          (sharp_normalized_def_ticket_at_exact _ _ _).mpr (nr y yy),
          ((nread _ _).mp h).2.2⟩
    exact ⟨fun x xx h => dy.irrefl _ xx ((co _ _ xx xx).mp h),
      fun _ _ _ x y z xy yz => (co _ _ x z).mpr (dy.trans _ _ _ x y z
        ((co _ _ x y).mp xy) ((co _ _ y z).mp yz)),
      fun _ _ x y => (dy.linear _ _ x y).elim Or.inl (fun h =>
        .inr (h.elim (fun e => .inl ((co _ _ x y).mpr e)) (fun e => .inr ((co _ _ y x).mpr e)))),
      fun Z sub h => by
        obtain ⟨x,xx,least⟩ := dy.least Z sub h
        exact ⟨x,xx,fun y yy => (least _ yy).elim Or.inl (fun h =>
          .inr ((co _ _ (sub _ xx) (sub _ yy)).mpr h))⟩⟩
  obtain ⟨S,s,r⟩ := sharp_actual_ordinal_fibres_wellorder V.omega_ord bm localOrder
  exact ⟨Bound,L,S,bm,s,bRead,lRead,r⟩


end IU13B2.Dyadic.InternalTree.Loom
