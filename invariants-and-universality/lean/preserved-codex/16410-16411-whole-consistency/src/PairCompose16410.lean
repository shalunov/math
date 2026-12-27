import PairInduct16410

/-! Composition of arbitrary paired paths through an internal translated
cut graph. No addition or concatenation over the external naturals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {U : GroupCode M}
variable {Q L R f g d h B F x y a b : M.obj}

def RawTranslated (M : ZFCModel.{0}) (w z one m F x y u v pair cost : M.obj) : Prop :=
  ∃ a b i j s t A B, pair = M.ordered a b ∧ cost = M.ordered i j ∧
    MulValues M m x a A ∧ MulValues M m y b B ∧ IsRadius M w z s t ∧
    Add M z one u v i j s t ∧ CutTest M F A B s t

theorem dRawTranslated (M : ZFCModel.{0}) (w z one m F x y u v pair cost : Nat) :
    M.D (fun e => RawTranslated M (e w) (e z) (e one) (e m) (e F)
      (e x) (e y) (e u) (e v) (e pair) (e cost)) := by
  unfold RawTranslated
  repeat first | apply dMulValues | apply dCutTest | apply dIsRadius | apply dAdd |
    apply D.orderedEq | apply D.both | apply D.some

theorem translated_graph (U : GroupCode M) (F : M.obj) (q : Radius M)
    (hx : M.mem x U.carrier) (hy : M.mem y U.carrier) :
    ∃ W, ∀ a b, M.mem a U.carrier → M.mem b U.carrier → ∀ r : Radius M,
      r.small W a b ↔ ∃ v : Radius M, q.sum r v ∧ v.small F (U.prod x a) (U.prod y b) := by
  obtain ⟨X,P⟩ := M.cartesian U.carrier U.carrier
  obtain ⟨Q,T⟩ := M.cartesian M.omega M.omega
  let env := push M.omega (push M.empty (push M.one (push U.mul (push F (push x
    (push y (push q.num (M.env q.den))))))))
  obtain ⟨W,G⟩ := M.relate X Q env
    (fun e => RawTranslated M (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 10) (e 0) (e 1))
    (dRawTranslated M 5 6 7 8 9 10 11 12 13 0 1)
  change M.Rel X Q W (RawTranslated M M.omega M.empty M.one U.mul F x y q.num q.den) at G
  refine ⟨W,?_⟩
  intro a b ha hb r
  unfold Radius.small
  rw [G.2 _ _ ((P _).mpr ⟨a,b,ha,hb,rfl⟩) ((T _).mpr ⟨_,_,r.numNat,r.denNat,rfl⟩)]
  constructor
  · rintro ⟨_,_,_,_,_,_,A,B,ab,ij,left,right,rad,add,cut⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj ab
    obtain ⟨rfl,rfl⟩ := ordered_inj ij
    let v := actual_radius rad
    rw [(mul_values_iff U hx ha).mp left,(mul_values_iff U hy hb).mp right]
    exact ⟨v,(add_iff q r v).mp add,(cut_test_iff v _ _ _).mp cut⟩
  · rintro ⟨s,sum,k⟩
    exact ⟨a,b,_,_,_,_,_,_,rfl,rfl,(mul_values_iff U hx ha).mpr rfl,
      (mul_values_iff U hy hb).mpr rfl,radius_valid s,(add_iff _ _ _).mpr sum,
      (cut_test_iff s _ _ _).mpr k⟩

theorem PairGraph.compose (P : PairGraph U Q L R f g d h B F)
    (hx : M.mem x U.carrier) (hy : M.mem y U.carrier)
    (ha : M.mem a U.carrier) (hb : M.mem b U.carrier)
    {q r s : Radius M} (sum : q.sum r s) (left : q.small F x y) (right : r.small F a b) :
    s.small F (U.prod x a) (U.prod y b) := by
  obtain ⟨W,read⟩ := translated_graph U F q hx hy
  have total : (a = U.id ∧ b = U.id) ∨ ∃ v : Radius M, v.le r ∧ v.small W a b := by
    apply paired_induction U W _ _ ((P.read _ _ ha hb _).mp right)
    · intro a b ha hb u row
      obtain ⟨v,add⟩ := radius_sum_exists q u
      exact (read _ _ ha hb _).mpr ⟨v,add,P.append hx hy ha hb add left row⟩
    · intro i j k l hi hj hk hl u v w uv hit row
      obtain ⟨p,add,t⟩ := (read _ _ hi hj u).mp hit
      obtain ⟨s',ps⟩ := radius_sum_exists p v
      obtain ⟨r',qr⟩ := radius_sum_exists q w
      have ans := P.append (product_mem U hx hi) (product_mem U hy hj) hk hl ps t row
      have le := (price_assoc add uv ps qr).1
      refine (read _ _ (product_mem U hi hk) (product_mem U hj hl) _).mpr ⟨r',qr,?_⟩
      have xeq : U.prod (U.prod x i) k = U.prod x (U.prod i k) := U.assoc _ _ _ hx hi hk
      have yeq : U.prod (U.prod y j) l = U.prod y (U.prod j l) := U.assoc _ _ _ hy hj hl
      rw [← xeq,← yeq]
      exact P.upper (product_mem U (product_mem U hx hi) hk)
        (product_mem U (product_mem U hy hj) hl) le ans
  rcases total with ⟨rfl,rfl⟩|⟨v,le,w⟩
  · have ex : U.prod x U.id = x := (U.unit_law _ hx).2
    have ey : U.prod y U.id = y := (U.unit_law _ hy).2
    rw [ex,ey]
    exact P.upper hx hy (radius_sum_strict_left sum).1 left
  · obtain ⟨u,add,hit⟩ := (read _ _ ha hb _).mp w
    exact P.upper (product_mem U hx ha) (product_mem U hy hb) (price_mono_right le add sum) hit

theorem PairGraph.identity (P : PairGraph U Q L R f g d h B F) (q : Radius M) :
    q.small F U.id U.id := by
  have nw := M.laws.infinity.1.1
  have L0 := FreeWord.empty_map (M := M) U.carrier
  have E := FreeWord.empty_map (M := M) Q
  obtain ⟨u,S⟩ := word_scan_exists U nw L0
  have nt : M.mem M.empty (M.succ M.empty) := (M.mem_succ _ _).mpr (.inr rfl)
  have prod := (raw_word_value U nw L0).mpr ⟨u,S,S.start ▸ (S.map.2 _ nt).2⟩
  obtain ⟨t,T⟩ := budget_tape_exists nw P.product E (fun i hi => (M.laws.empty_spec i hi).elim)
  exact (P.read _ _ U.unit_mem U.unit_mem q).mpr
    ⟨radius_valid q,_,_,_,_,_,_,nw,L0,L0,E,prod,prod,fun i _ _ _ hi => (M.laws.empty_spec i hi).elim,
      (tape_code_iff nw E rfl).mpr T,.inl ⟨rfl,_,rfl,T.initial ▸ (T.graph.2 _ nt).2⟩⟩

theorem PairGraph.compare {Q' L' R' f' g' d' h' B' J : M.obj}
    (P : PairGraph U Q L R f g d h B F) (T : PairGraph U Q' L' R' f' g' d' h' B' J)
    (row : ∀ a b, M.mem a U.carrier → M.mem b U.carrier → ∀ u : Radius M,
      PairedRow M M.omega M.empty L R f g d h B a b (M.ordered u.num u.den) → u.small J a b)
    (hx : M.mem x U.carrier) (hy : M.mem y U.carrier) (q : Radius M) (hit : q.small F x y) :
    q.small J x y := by
  rcases paired_induction U J row (fun _ _ _ _ i j k l _ u _ sum z edge =>
      T.compose i j k l sum z (row _ _ k l u edge)) ((P.read _ _ hx hy q).mp hit)
    with ⟨rfl,rfl⟩|⟨_,le,k⟩
  · exact T.identity q
  · exact T.upper hx hy le k

end IU16410.DouchaMixed
