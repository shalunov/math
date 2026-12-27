import InnerRows16410
/-! Least inner cardinal strictly above a given set of ordinal values.
Ambient choice is used only for an upper bound, not in the inner structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Test
variable {M : ZFCModel.{0}} {i f c r w : Obj M}

theorem obj_compare {x y : Obj M} (a : M.Ordinal x.val) (b : M.Ordinal y.val) :
    x=y ∨ mem M x y ∨ mem M y x := Or.imp Subtype.ext id (compare_ord a b)

theorem high (A : M.obj) :
    ∃ j : Obj M, Inf M (omegaL M) j ∧ ∀ y, M.mem y A → M.Ordinal y → M.mem y j.val := by
  obtain ⟨D,d⟩ := M.defineSet A M.Ordinal (ord_df (DF.input M))
  have u := union_ord (A := D) (fun _ h => ((d _).mp h).2)
  obtain ⟨v,o,s,t⟩ := larger u M.omega_ord
  obtain ⟨l,b,p⟩ := M.laws.choice (M.power v)
  obtain ⟨k,h,z,_⟩ := initial b
  have a : M.mem v k := by
    have n : ¬ M.sub k v := fun e => M.cantor v
      (ZFCModel.trans (small_of_equinum p) (ZFCModel.trans (small_of_equinum z) (sub_bound e)))
    rcases compare_ord o h.1 with rfl|q|q
    · exact (n fun _ m => m).elim
    · exact q
    exact (n (o.1 _ q)).elim
  have bound (x) (r : M.Ordinal x) (m : M.sub x v) : M.mem x k := by
    rcases compare_ord r o with rfl|y|y
    · exact a
    · exact h.1.1 _ a _ y
    exact (not_self M _ (m _ y)).elim
  exact ⟨⟨_,inL_ordinal h.1⟩,⟨cardL_of_card h,.inr (bound _ M.omega_ord t)⟩,
    fun y m n => bound _ n (fun x e => s _ ((M.laws.union_spec _ _).mpr
      ⟨_,(d _).mpr ⟨m,n⟩,e⟩))⟩

def Above (M : ZFCModel.{0}) (w f i c : Obj M) :=
  Inf M w c ∧ ∀ r y, mem M r i → hit M f r y → mem M y c

theorem above_test (M : ZFCModel.{0}) :
    Test M (fun s => Above M (s 1) (s 2) (s 3) (s 0)) := by
  unfold Above; apply Test.both;apply inf_test;inner16410

theorem least_above (i f : Obj M) (h : ∀ r y, mem M r i → hit M f r y → M.Ordinal y.val) :
    ∃ c, Above M (omegaL M) f i c ∧
      ∀ d, mem M d c → ¬Above M (omegaL M) f i d := by
  obtain ⟨j,a,m⟩ := high (M := M) (M.sUnion (M.sUnion f.val))
  have t : Above M (omegaL M) f i j := by
    refine ⟨a,fun r y u v => m _ ?_ (h _ _ u v)⟩
    have p : M.mem (M.pair r.val y.val) (M.ordered r.val y.val) :=
      (M.laws.pair_spec _ _ _).mpr (.inr rfl)
    exact (M.laws.union_spec _ _).mpr ⟨_,(M.laws.union_spec _ _).mpr ⟨_,v,p⟩,
      (M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  obtain ⟨p,q⟩ := above_test M
  let s := push (omegaL M) (push f (fun _ => i))
  obtain ⟨B,b⟩ := obj_separation p s (sucL M j)
  have e (x) : mem M x B ↔ mem M x (sucL M j) ∧ Above M (omegaL M) f i x :=
    (b _).trans (and_congr Iff.rfl (q _))
  have g : B≠emptyL M := by
    have z := (e j).mpr ⟨(M.mem_succ _ _).mpr (.inr rfl),t⟩
    intro y;rw [y] at z;exact M.laws.empty_spec _ z
  obtain ⟨c,l,v⟩ := obj_foundation B g
  obtain ⟨w,r⟩ := (e _).mp l
  exact ⟨c,r,fun d u y => v _ u ((e _).mpr ⟨(successor_ord a.1.1).1 _ w _ u,y⟩)⟩

theorem num_uniq (o : M.Ordinal i.val)
    (h : ∀ r, mem M r i → ∃! y, Num M w r y) {x y : Obj M}
    (a : Num M w i x) (b : Num M w i y) : x=y := by
  have no {u v : Obj M} (p : Num M w i u) (q : Num M w i v) (r : mem M u v) : False := by
    obtain ⟨g,l,t⟩ := q
    obtain ⟨j,m,z⟩ := (l.2 u).mp ⟨r,p.choose_spec.1.1⟩
    obtain ⟨u',a',e,d⟩ := t _ m
    have b' : Num M w j u := by
      rw [e _ z];exact ⟨g,d,fun k n => t _ (o.1 _ m _ n)⟩
    obtain ⟨d',w',n⟩ := restriction o p m
    have eq := (h j m).unique n b'
    rw [eq] at w';exact not_self M _ w'
  exact (obj_compare (x := x) (y := y) a.choose_spec.1.1.1.1 b.choose_spec.1.1.1.1).elim id
    (fun z => z.elim (fun u => (no a b u).elim) (fun u => (no b a u).elim))
end IU16410.Construct
