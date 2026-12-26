import InternalFiniteAxis16410
import SINWordScan16410

/-! Pointwise bilinearity of genuine finite products on one actual
common finite roster. This is the internal finite-sum law needed
after padding the incidence support to a common domain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6900000

namespace IU16410.CentralPool.FiniteAxes
open ZFCModel
open SINMetric (product_mem WordValue WordScan)
open Heisenberg (assoc unitL unitR Abelian center_swap)
variable {M : ZFCModel.{0}}

private def RawProd (M : ZFCModel.{0}) (mul x y z : M.obj) : Prop :=
  ∃ a, a = M.ordered x y ∧ M.atPair mul a z

private theorem dRawProd (M : ZFCModel.{0}) (mul x y z : Nat) :
    M.D (fun s => RawProd M (s mul) (s x) (s y) (s z)) := by unfold RawProd; sets16410

private theorem raw_prod (G : GroupCode M) {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    RawProd M G.mul x y z ↔ G.prod x y = z := by
  obtain ⟨P,hP,f⟩ := G.binary
  exact ⟨fun ⟨_,rfl,p⟩ => map_at f p,
    fun p => ⟨_,rfl,p ▸ (f.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩⟩

private theorem prev_of_succ_prefix {i n : M.obj} (hn : M.mem n M.omega)
    (h : M.mem (M.succ i) (M.succ n)) : M.mem i n := by
  rcases (M.mem_succ _ _).mp h with t|rfl
  · exact M.omega_ord.2.1 _ hn _ t _ ((M.mem_succ i i).mpr (.inr rfl))
  · exact (M.mem_succ _ _).mpr (.inr rfl)

private theorem exchange4 (G : GroupCode M) (ac : Abelian G) {a b c d : M.obj}
    (aC : M.mem a G.carrier) (bC : M.mem b G.carrier)
    (cC : M.mem c G.carrier) (dC : M.mem d G.carrier) :
    G.prod (G.prod a b) (G.prod c d) = G.prod (G.prod a c) (G.prod b d) := by
  rw [← assoc G (product_mem G aC bC) cC dC,center_swap G ac aC bC cC,
    assoc G (product_mem G aC cC) bC dC]

/-- The product of the pointwise sum is the sum of the two products,
with actual internal words on the identical internal finite index set. -/
theorem common_roster_product (G : GroupCode M) (comm : Abelian G) {n l r w a b c : M.obj}
    (hn : M.mem n M.omega) (L : M.Map l n G.carrier) (R : M.Map r n G.carrier)
    (_W : M.Map w n G.carrier)
    (pin : ∀ i, M.mem i n → M.app w i = G.prod (M.app l i) (M.app r i))
    (vL : WordValue G l n a) (vR : WordValue G r n b) (vW : WordValue G w n c) :
    G.prod a b = c := by
  obtain ⟨p,ps,atA⟩ := vL
  obtain ⟨q,qs,atB⟩ := vR
  obtain ⟨t,ts,atC⟩ := vW
  let Good i := ∀ x y z, M.atPair p i x → M.atPair q i y → M.atPair t i z → RawProd M G.mul x y z
  have all : ∀ i, M.mem i M.omega → Good i := by
    refine M.induct (push p (push q (push t (M.env G.mul))))
      (fun s => ∀ x y z, M.atPair (s 1) (s 0) x → M.atPair (s 2) (s 0) y →
        M.atPair (s 3) (s 0) z → RawProd M (s 4) x y z)
      (by repeat first | apply dRawProd | apply D.every | apply D.imp | apply D.atPair) ?_ ?_
    · change Good M.empty
      intro x y z px qy tz
      have ex := (map_at ps.map px).symm.trans ps.start
      have ey := (map_at qs.map qy).symm.trans qs.start
      have ez := (map_at ts.map tz).symm.trans ts.start
      subst x y z
      exact (raw_prod G G.unit_mem G.unit_mem).mpr (unitL G G.unit_mem)
    · intro i _hi ih
      change Good i at ih
      change Good (M.succ i)
      intro x y z px qy tz
      have inN := prev_of_succ_prefix hn (pair_domain ps.map px).1
      have inTop := (M.mem_succ n i).mpr (.inl inN)
      have pC := (ps.map.2 _ inTop).1
      have qC := (qs.map.2 _ inTop).1
      have PHi := (ps.map.2 _ inTop).2
      have QHi := (qs.map.2 _ inTop).2
      have THi := (ts.map.2 _ inTop).2
      have combine := (raw_prod G pC qC).mp (ih _ _ _ PHi QHi THi)
      have ex : M.app p (M.succ i) = x := map_at ps.map px
      have ey : M.app q (M.succ i) = y := map_at qs.map qy
      have ez : M.app t (M.succ i) = z := map_at ts.map tz
      have eq : G.prod (M.app p (M.succ i)) (M.app q (M.succ i)) = M.app t (M.succ i) := by
        rw [ps.step i inN,qs.step i inN,ts.step i inN,pin i inN,← combine,
          exchange4 G comm pC (L.2 _ inN).1 qC (R.2 _ inN).1]
      exact (raw_prod G (pair_domain ps.map px).2 (pair_domain qs.map qy).2).mpr
        ((congrArg (fun u => G.prod u y) ex.symm).trans
          ((congrArg (G.prod (M.app p (M.succ i))) ey.symm).trans (eq.trans ez)))
  exact (raw_prod G (pair_domain ps.map atA).2 (pair_domain qs.map atB).2).mp
    (all n hn _ _ _ atA atB atC)

/-- An internally finite word of unit letters still has unit product at
every nonstandard finite length. -/
theorem unit_word_value (G : GroupCode M) {n l x : M.obj} (hn : M.mem n M.omega)
    (_L : M.Map l n G.carrier) (e : ∀ i, M.mem i n → M.app l i = G.id)
    (word : WordValue G l n x) : x = G.id := by
  obtain ⟨p,ps,px⟩ := word
  let P i := ∀ y, M.atPair p i y → y = G.id
  have all : ∀ i, M.mem i M.omega → P i := by
    refine M.induct (push p (M.env G.id))
      (fun s => ∀ y, M.atPair (s 1) (s 0) y → y = s 2) (by sets16410) ?_ ?_
    · change P M.empty
      exact fun _ q => (map_at ps.map q).symm.trans ps.start
    · intro i hi ih
      change P i at ih
      change P (M.succ i)
      intro y py
      have ni := prev_of_succ_prefix hn (pair_domain ps.map py).1
      have it := (M.mem_succ n i).mpr (.inl ni)
      have eq : M.app p (M.succ i) = y := map_at ps.map py
      rw [← eq,ps.step _ ni,ih _ (ps.map.2 _ it).2,e _ ni,unitL G G.unit_mem]
  exact all n hn x px

end IU16410.CentralPool.FiniteAxes

#print axioms IU16410.CentralPool.FiniteAxes.common_roster_product
#print axioms IU16410.CentralPool.FiniteAxes.unit_word_value
