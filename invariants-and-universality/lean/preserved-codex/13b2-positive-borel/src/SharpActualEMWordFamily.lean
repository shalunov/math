import InternalMaps16410
import Selection16410

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Exact moving addresses of the actual tagged operand word of a row.
A reverse choice of a slot for each address witnesses countability.
The proof does not require standardness of the ambient natural numbers. -/
theorem sharp_actual_em_row_support_graph {Codes Words Terms Key ℓ : V.obj}
    (terms : V.Product Codes Words Terms)
    (words : ∀ w, V.mem w Words ↔ V.Map w V.omega Key) :
    ∃ s, V.Map s Terms (V.power ℓ) ∧
      (∀ t, V.mem t Terms → V.AtMost (V.app s t) V.omega) ∧
      ∀ c w i, V.mem c Codes → V.mem w Words →
        (V.mem i (V.app s (V.ordered c w)) ↔
          V.mem i ℓ ∧ ∃ n, V.mem n V.omega ∧ V.atPair w n (V.ordered V.empty i)) := by
  obtain ⟨G,gr⟩ := V.relate Terms (V.power ℓ) (push ℓ (push V.omega (V.env V.empty)))
    (fun u => ∃ c w, u 0 = V.ordered c w ∧ ∀ i, V.mem i (u 1) ↔
      V.mem i (u 2) ∧ ∃ n q, V.mem n (u 3) ∧ q = V.ordered (u 4) i ∧ V.atPair w n q)
    (by int16410)
  change V.Rel Terms (V.power ℓ) G (fun t B => ∃ c w, t = V.ordered c w ∧
    ∀ i, V.mem i B ↔ V.mem i ℓ ∧ ∃ n q, V.mem n V.omega ∧
      q = V.ordered V.empty i ∧ V.atPair w n q) at gr
  obtain ⟨s,sm,sr⟩ := select gr (fun t tt => by
    obtain ⟨c,w,_,_,e⟩ := (terms _).mp tt
    obtain ⟨B,br⟩ := V.cut ℓ (push V.omega (push V.empty (V.env w)))
      (fun u => ∃ n q, V.mem n (u 1) ∧ q = V.ordered (u 2) (u 0) ∧ V.atPair (u 3) n q)
      (by int16410)
    exact ⟨B,(V.laws.power_spec _ _).mpr (fun i ib => ((br _).mp ib).1),c,w,e,br⟩)
  have read (c w i : V.obj) (cc : V.mem c Codes) (ww : V.mem w Words) :
      V.mem i (V.app s (V.ordered c w)) ↔
        V.mem i ℓ ∧ ∃ n, V.mem n V.omega ∧ V.atPair w n (V.ordered V.empty i) := by
    obtain ⟨d,v,e,r⟩ := sr _ ((terms _).mpr ⟨c,w,cc,ww,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    refine (r i).trans (and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨n,q,nn,rfl,h⟩
      exact ⟨n,nn,h⟩
    · exact fun ⟨n,nn,h⟩ => ⟨n,_,nn,rfl,h⟩
  refine ⟨s,sm,?_,read⟩
  intro t tt
  obtain ⟨c,w,cc,ww,rfl⟩ := (terms _).mp tt
  obtain ⟨J,jr⟩ := V.relate (V.app s (V.ordered c w)) V.omega (push V.empty (V.env w))
    (fun u => ∃ q, q = V.ordered (u 2) (u 0) ∧ V.atPair (u 3) (u 1) q) (by int16410)
  change V.Rel (V.app s (V.ordered c w)) V.omega J (fun i n =>
    ∃ q, q = V.ordered V.empty i ∧ V.atPair w n q) at jr
  obtain ⟨f,fm,fr⟩ := select jr (fun i ii => by
    obtain ⟨_,n,nn,hit⟩ := (read c w i cc ww).mp ii
    exact ⟨n,nn,_,rfl,hit⟩)
  refine ⟨f,fm,?_⟩
  intro i j ii jj eq
  obtain ⟨_,rfl,hi⟩ := fr _ ii
  obtain ⟨_,rfl,hj⟩ := fr _ jj
  rw [eq] at hi
  have mw := (words _).mp ww
  exact (ordered_inj (M := V) ((map_at mw hi).symm.trans (map_at mw hj))).2

/-- One common local alphabet for all supported terms.  All named
ordinals and the mark may be used without enlarging the moving support. -/
theorem sharp_actual_em_alphabet (V : ZFCModel.{0}) (B γ A : V.obj) :
    ∃ Fixed Key, (∀ x, V.mem x Fixed ↔ V.mem x γ ∨ x = A) ∧
      (∀ z, V.mem z Key ↔ (∃ i, V.mem i B ∧ z = V.ordered V.empty i) ∨
        (∃ x, V.mem x Fixed ∧ z = V.ordered (V.succ V.empty) x)) := by
  let Fixed := V.sUnion (V.pair γ (V.singleton A))
  have fixed (x : V.obj) : V.mem x Fixed ↔ V.mem x γ ∨ x = A := by
    unfold Fixed
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨y,hy,xy⟩
      rcases (V.laws.pair_spec _ _ _).mp hy with rfl|rfl
      · exact .inl xy
      · exact .inr (((V.laws.pair_spec _ _ _).mp xy).elim id id)
    · rintro (xg|rfl)
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),xg⟩
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  have tagged (a X : V.obj) : ∃ L, ∀ p, V.mem p L ↔ ∃ x, V.mem x X ∧ p = V.ordered a x := by
    obtain ⟨L,pl⟩ := V.cartesian (V.singleton a) X
    refine ⟨L,fun p => (pl p).trans ?_⟩
    constructor
    · rintro ⟨b,x,hb,xx,rfl⟩
      rcases (V.laws.pair_spec _ _ _).mp hb with rfl|rfl <;> exact ⟨x,xx,rfl⟩
    · exact fun ⟨x,xx,e⟩ => ⟨_,_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),xx,e⟩
  obtain ⟨L,l⟩ := tagged V.empty B
  obtain ⟨R,r⟩ := tagged (V.succ V.empty) Fixed
  refine ⟨Fixed,V.sUnion (V.pair L R),fixed,fun p => ?_⟩
  rw [V.laws.union_spec,← l p,← r p]
  constructor
  · rintro ⟨X,xlr,px⟩
    rcases (V.laws.pair_spec _ _ _).mp xlr with rfl|rfl
    · exact .inl px
    · exact .inr px
  · rintro (pl|pr)
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),pl⟩
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),pr⟩

/-- Simultaneously choose all constant words with the specified tag.
The chosen terms are actual arguments of W, with their whole infinite
operand words.  This is useful when the next comparison names a
predecessor which was found only after another term was evaluated. -/
theorem sharp_actual_em_constant_terms {U Key Words L W I tag c : V.obj}
    (words : ∀ w, V.mem w Words ↔ V.Map w V.omega Key)
    (wm : V.Map W L U)
    (legal : ∀ i, V.mem i I → V.mem (V.ordered tag i) Key)
    (value : V.obj → V.obj)
    (read : ∀ i w, V.mem i I → V.mem w Words → V.atPair w V.empty (V.ordered tag i) →
      V.atPair W (V.ordered c w) (value i)) :
    ∃ C, V.Map C I L ∧ (∀ i, V.mem i I → V.app W (V.app C i) = value i) ∧
      ∀ i, V.mem i I → ∃ w, V.mem w Words ∧ V.app C i = V.ordered c w ∧
        ∀ n, V.mem n V.omega → V.atPair w n (V.ordered tag i) := by
  obtain ⟨J,jr⟩ := V.relate I L (push Words (push c (push tag (V.env V.omega))))
    (fun s => ∃ w q, V.mem w (s 2) ∧ s 1 = V.ordered (s 3) w ∧
      q = V.ordered (s 4) (s 0) ∧ ∀ n, V.mem n (s 5) → V.atPair w n q) (by int16410)
  change V.Rel I L J (fun i t => ∃ w q, V.mem w Words ∧ t = V.ordered c w ∧
    q = V.ordered tag i ∧ ∀ n, V.mem n V.omega → V.atPair w n q) at jr
  obtain ⟨C,cm,cr⟩ := select jr (fun i ii => by
    obtain ⟨w,rel⟩ := V.relate V.omega Key (V.env (V.ordered tag i))
      (fun u => u 1 = u 2) (by int16410)
    change V.Rel V.omega Key w (fun _ y => y = V.ordered tag i) at rel
    obtain ⟨mw,_⟩ := rel.map (fun _ _ => ⟨_,legal _ ii,rfl,fun _ _ h => h⟩)
    have eq (n : V.obj) (nn : V.mem n V.omega) : V.atPair w n (V.ordered tag i) :=
      (rel.2 _ _ nn (legal _ ii)).mpr rfl
    have ww := (words _).mpr mw
    have hit := read _ _ ii ww (eq _ V.laws.infinity.1.1)
    exact ⟨_,(pair_domain wm hit).1,w,_,ww,rfl,rfl,eq⟩)
  refine ⟨C,cm,?_,?_⟩
  · intro i ii
    obtain ⟨w,q,ww,e,rfl,r⟩ := cr _ ii
    rw [e]
    exact map_at wm (read _ _ ii ww (r _ V.laws.infinity.1.1))
  · intro i ii
    obtain ⟨w,q,ww,e,rfl,r⟩ := cr _ ii
    exact ⟨w,ww,e,r⟩

/-- A precise description of the words whose moving addresses are in B.
Fixed tags do not contribute to the support. -/
def sharpEMSupportedWord (V : ZFCModel.{0}) (B γ A w : V.obj) : Prop :=
  ∀ n, V.mem n V.omega →
    (∃ i, V.mem i B ∧ V.atPair w n (V.ordered V.empty i)) ∨
    (∃ x, (V.mem x γ ∨ x = A) ∧ V.atPair w n (V.ordered (V.succ V.empty) x))

/-- Every originally represented word with this support belongs to the
actual local word stock, as the very same graph. -/
theorem sharp_actual_em_narrow_word {B γ A Fixed Key w Big : V.obj}
    (fixed : ∀ x, V.mem x Fixed ↔ V.mem x γ ∨ x = A)
    (key : ∀ z, V.mem z Key ↔ (∃ i, V.mem i B ∧ z = V.ordered V.empty i) ∨
      (∃ x, V.mem x Fixed ∧ z = V.ordered (V.succ V.empty) x))
    (mw : V.Map w V.omega Big) (supported : sharpEMSupportedWord V B γ A w) :
    V.Map w V.omega Key := by
  refine ⟨mw.1,fun n hn => ⟨(key _).mpr ?_,(mw.2 _ hn).2⟩⟩
  rcases supported n hn with ⟨i,ib,wi⟩|⟨x,xf,wx⟩
  · exact .inl ⟨i,ib,map_at mw wi⟩
  · exact .inr ⟨x,(fixed _).mpr xf,map_at mw wx⟩

/-- Narrow every supported term simultaneously, with no recoding of its
row or word.  In particular this applies to the union of all supports
on an internal descending chain. -/
theorem sharp_actual_em_all_supported_rows
    {B γ A Fixed Key Small Big Words Codes Terms Rows ℓ s : V.obj}
    (fixed : ∀ x, V.mem x Fixed ↔ V.mem x γ ∨ x = A)
    (key : ∀ z, V.mem z Key ↔ (∃ i, V.mem i B ∧ z = V.ordered V.empty i) ∨
      (∃ x, V.mem x Fixed ∧ z = V.ordered (V.succ V.empty) x))
    (big : ∀ z, V.mem z Big ↔ (∃ i, V.mem i ℓ ∧ z = V.ordered V.empty i) ∨
      (∃ x, (V.mem x γ ∨ x = A) ∧ z = V.ordered (V.succ V.empty) x))
    (words : ∀ w, V.mem w Words ↔ V.Map w V.omega Big)
    (small : ∀ w, V.mem w Small ↔ V.Map w V.omega Key)
    (terms : V.Product Codes Words Terms) (rows : V.Product Codes Small Rows)
    (read : ∀ c w i, V.mem c Codes → V.mem w Words →
      (V.mem i (V.app s (V.ordered c w)) ↔
        V.mem i ℓ ∧ ∃ n, V.mem n V.omega ∧ V.atPair w n (V.ordered V.empty i))) :
    ∀ t, V.mem t Terms → V.sub (V.app s t) B → V.mem t Rows := by
  intro t tt sub
  obtain ⟨c,w,cc,ww,rfl⟩ := (terms _).mp tt
  have mw := (words _).mp ww
  refine (rows _).mpr ⟨c,w,cc,(small _).mpr (sharp_actual_em_narrow_word fixed key mw ?_),rfl⟩
  intro n nn
  obtain ⟨nk,wn⟩ := mw.2 n nn
  rcases (big _).mp nk with ⟨i,il,e⟩|⟨x,xf,e⟩
  · have hit : V.atPair w n (V.ordered V.empty i) := e ▸ wn
    exact .inl ⟨i,sub _ ((read c w i cc ww).mpr ⟨il,n,nn,hit⟩),hit⟩
  · exact .inr ⟨x,xf,e ▸ wn⟩

end IU13B2.Dyadic.InternalTree.Loom
