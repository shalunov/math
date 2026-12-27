import FreeWordRunFromStack16410

/-! First-order finite-run membership and the actual table of
normalized concatenation on the internally reduced words. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7600000
set_option maxRecDepth 6600

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private def AllSteps (M : ZFCModel.{0}) (opp word n trace : M.obj) : Prop :=
  ∀ i j x a y, M.mem i n → j = M.succ i →
    M.atPair trace i x → M.atPair word i a → M.atPair trace j y →
    Step M opp x a y

private theorem dAllSteps (M : ZFCModel.{0}) (opp word n trace : Nat) :
    M.D (fun s => AllSteps M (s opp) (s word) (s n) (s trace)) := by
  unfold AllSteps
  iterate 5 apply D.every
  exact (D.atom M 4 (n+5)).imp ((D.succEq M 3 4).imp
    ((D.atPair M (trace+5) 4 2).imp ((D.atPair M (word+5) 4 1).imp
    ((D.atPair M (trace+5) 3 0).imp (dStep M (opp+5) 2 1 0)))))

def RawRun (M : ZFCModel.{0}) (W opp word n start trace zTag : M.obj) : Prop :=
  ∃ b, b = M.succ n ∧ M.Map trace b W ∧ M.atPair trace zTag start ∧ AllSteps M opp word n trace

theorem dRawRun (M : ZFCModel.{0}) (W opp word n start trace zTag : Nat) :
    M.D (fun s => RawRun M (s W) (s opp) (s word) (s n) (s start) (s trace) (s zTag)) := by
  unfold RawRun
  apply D.some
  exact (D.succEq M 0 (n+1)).both ((D.graph M (trace+1) 0 (W+1)).both
    ((D.atPair M (trace+1) (zTag+1) (start+1)).both
      (dAllSteps M (opp+1) (word+1) (n+1) (trace+1))))

private theorem last_mem (n : M.obj) : M.mem n (M.succ n) :=
  (M.mem_succ _ _).mpr (.inr rfl)

private theorem zero_in_succ {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

private theorem next_mem {i n : M.obj} (hn : M.mem n M.omega) (hi : M.mem i n) :
    M.mem (M.succ i) (M.succ n) := by
  have h := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)
  rcases M.omega_ord.2.2 _ _ h hn with e|e|e
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl e)
  · rcases (M.mem_succ _ _).mp e with j|j
    · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ j)).elim
    · exact (not_self M _ (j ▸ hi)).elim

theorem raw_run_iff {A W opp word n start trace : M.obj}
    (H : M.Map word n A) (hn : M.mem n M.omega) :
    RawRun M W opp word n start trace M.empty ↔ FiniteRun M W opp word n start trace := by
  constructor
  · rintro ⟨_,rfl,T,tzero,D⟩
    refine ⟨T,map_at T tzero,fun i hi => ?_⟩
    exact D i _ _ _ _ hi rfl (T.2 _ ((M.mem_succ _ _).mpr (.inl hi))).2
      (H.2 _ hi).2 (T.2 _ (next_mem hn hi)).2
  · intro T
    refine ⟨M.succ n,rfl,T.map,T.start_eq ▸ (T.map.2 _ (zero_in_succ hn)).2,?_⟩
    rintro i _ x a y hi rfl ix ia iy
    exact map_at T.map iy ▸ (map_at H ia ▸ (map_at T.map ix ▸ T.step i hi))

def ProductRaw (M : ZFCModel.{0}) (A W opp omega zTag x y out : M.obj) : Prop :=
  ∃ r k p, y = M.ordered k r ∧ M.mem k omega ∧ M.Map r k A ∧
    RawRun M W opp r k x p zTag ∧ M.atPair p k out

theorem dProductRaw (M : ZFCModel.{0}) (A W opp omega zTag x y out : Nat) :
    M.D (fun s => ProductRaw M (s A) (s W) (s opp) (s omega) (s zTag) (s x) (s y) (s out)) := by
  unfold ProductRaw
  iterate 3 apply D.some
  exact (D.orderedEq M (y+3) 1 2).both ((D.atom M 1 (omega+3)).both
    ((D.graph M 2 1 (A+3)).both ((dRawRun M (W+3) (opp+3) 2 1 (x+3) 0 (zTag+3)).both
      (D.atPair M 0 1 (out+3)))))

structure ProductTable (M : ZFCModel.{0}) (A W opp D op : M.obj) : Prop where
  domain : M.Product W W D
  map : M.Map op D W
  eval : ∀ x y k r p, M.mem x W → M.mem y W → y = M.ordered k r →
    M.mem k M.omega → M.Map r k A → FiniteRun M W opp r k x p →
    M.app op (M.ordered x y) = M.app p k

/-- The operation is a genuine graph on the product of the original
model sets. Its value is the unique final state of the normalized
concatenation, not a set supplied as a hypothesis. -/
theorem normalized_product_table {A W opp : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z) :
    ∃ D op, ProductTable M A W opp D op := by
  obtain ⟨C,hD⟩ := M.cartesian W W
  obtain ⟨op,h⟩ := M.relate C W (push A (push W (push opp (push M.omega (M.env M.empty)))))
    (fun s => ∃ x y, s 0 = M.ordered x y ∧
      ProductRaw M (s 2) (s 3) (s 4) (s 5) (s 6) x y (s 1))
    (D.some (D.some ((D.orderedEq M 2 1 0).both (dProductRaw M 7 8 9 10 11 1 0 3))))
  change M.Rel C W op (fun d z => ∃ x y, d = M.ordered x y ∧
    ProductRaw M A W opp M.omega M.empty x y z) at h
  obtain ⟨Op,_⟩ := Rel.map h (fun d hd => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (hD _).mp hd
    obtain ⟨n,r,rfl,hn,R,_⟩ := (char _).mp hy
    obtain ⟨p,P,out⟩ := finite_run_from_stack char ((char _).mp hx) R hn
    refine ⟨M.app p n,(char _).mpr out,⟨x,_,rfl,r,n,p,rfl,hn,R,
      (raw_run_iff R hn).mpr P,(P.map.2 _ (last_mem n)).2⟩,?_⟩
    rintro z _ ⟨x',y',eq,r',n',q,e,_,Qr,Qraw,Qz⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    have Q := (raw_run_iff Qr hn).mp Qraw
    exact (map_at Q.map Qz).symm.trans (finite_run_agree char hn Q P _ (last_mem _)))
  refine ⟨C,op,hD,Op,fun x y k r p hx hy e hk R P => ?_⟩
  exact map_at Op ((h.2 _ _ ((hD _).mpr ⟨x,y,hx,hy,rfl⟩) (P.map.2 _ (last_mem k)).1).mpr
    ⟨x,y,rfl,r,k,p,e,hk,R,(raw_run_iff R hk).mpr P,(P.map.2 _ (last_mem k)).2⟩)

private theorem empty_run {W opp w : M.obj} (hw : M.mem w W) :
    ∃ p, FiniteRun M W opp M.empty M.empty w p := by
  obtain ⟨p,P,_,edge⟩ := append_map (empty_map W) hw
  exact ⟨p,P,map_at P edge,fun i h => (M.laws.empty_spec i h).elim⟩

/-- The actual table has both identity laws on the original word carrier. -/
theorem normalized_unit {A W opp D op x : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z)
    (T : ProductTable M A W opp D op) (hx : M.mem x W) :
    M.app op (M.ordered (M.ordered M.empty M.empty) x) = x ∧
    M.app op (M.ordered x (M.ordered M.empty M.empty)) = x := by
  let e := M.ordered M.empty M.empty
  have he : M.mem e W := (char _).mpr (empty_code A opp)
  constructor
  · obtain ⟨n,r,rfl,hn,R,red⟩ := (char _).mp hx
    obtain ⟨u,U,_⟩ := normalize char R hn
    obtain ⟨p,P,eq⟩ := U.to_finite R hn
    have read := original_reduced_prefix char R R hn hn (fun _ h => h) (fun _ _ => rfl) red U
    exact (T.eval e (M.ordered n r) n r p he hx rfl hn R P).trans
      ((eq _ (last_mem _)).trans read)
  · obtain ⟨p,P⟩ := empty_run (opp := opp) hx
    exact (T.eval x e M.empty M.empty p hx he rfl M.laws.infinity.1.1 (empty_map A) P).trans P.start_eq

end IU16410.FreeWord
