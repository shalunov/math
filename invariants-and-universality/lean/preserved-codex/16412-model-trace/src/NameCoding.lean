import ModelTrace

/-! Coding pairs (x,p) by ground indices below K. We use the two
internal bijections supplied by the Cohen model and its sequence
calculation. All graph formation takes place in the ground. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
universe u
namespace IU16410.ModelTrace
open NameProof Cardinal

variable {M : ZFCModel.{u}} {f g A B x y z : M.obj}

theorem map_entry (hf : M.Map f A B) (h : M.atPair f x y) :
    M.mem x A ∧ M.app f x = y := by
  obtain ⟨i,hi,e⟩ := hf.1 _ h
  obtain ⟨rfl,he⟩ := ordered_inj (M := M) e
  exact ⟨hi,he.symm⟩

theorem map_unique (hf : M.Map f A B) (h : M.atPair f x y) (h' : M.atPair f x z) :
    y = z := (map_entry (M := M) hf h).2.symm.trans (map_entry (M := M) hf h').2

theorem two_values (hx : M.mem x M.K) (hy : M.mem y M.K) :
    ∃ t, M.Map t M.omega M.K ∧ M.atPair t M.empty x ∧ M.atPair t M.one y := by
  classical
  have hd : FO M (fun s => ∃ n, M.mem n (s 1) ∧
      ((n = s 2 ∧ s 0 = M.ordered n (s 3)) ∨ (¬ n = s 2) ∧ s 0 = M.ordered n (s 4))) := by
    membership_formula
  obtain ⟨t,ht⟩ := separate hd (push M.omega (push M.empty (push x fun _ => y)))
    (bound M M.omega M.K)
  let V := fun n => if n = M.empty then x else y
  have hV (n) : M.mem (V n) M.K := by unfold V; split <;> assumption
  have spec (w) : M.mem w t ↔ ∃ n, M.mem n M.omega ∧ w = M.ordered n (V n) := by
    constructor
    · intro hw
      obtain ⟨n,hn,h⟩ := ((ht _).mp hw).2
      refine ⟨n,hn,?_⟩
      rcases h with ⟨he,h⟩|⟨he,h⟩
      · rw [show V n = x from ite_eq_left (show n = M.empty from he)]; exact h
      · rw [show V n = y from ite_eq_right (show n ≠ M.empty from he)]; exact h
    · rintro ⟨n,hn,rfl⟩
      refine (ht _).mpr ⟨ordered_bound (M := M) hn (hV n), n,hn,?_⟩
      by_cases h : n = M.empty
      · exact .inl ⟨h,congrArg (M.ordered n) (ite_eq_left h)⟩
      · exact .inr ⟨h,congrArg (M.ordered n) (ite_eq_right h)⟩
  have entry (n) (hn : M.mem n M.omega) : M.atPair t n (V n) := (spec _).mpr ⟨n,hn,rfl⟩
  have app (n) (hn : M.mem n M.omega) : M.app t n = V n := by
    apply M.laws.application _ _ _ (entry _ hn)
    intro u hu
    obtain ⟨k,_,e⟩ := (spec _).mp hu
    obtain ⟨rfl,he⟩ := ordered_inj (M := M) e
    exact he
  refine ⟨t,⟨?_,?_⟩,?_,?_⟩
  · intro w hw
    obtain ⟨n,hn,he⟩ := (spec _).mp hw
    exact ⟨n,hn,by rw [app n hn]; exact he⟩
  · intro n hn
    rw [app n hn]
    exact ⟨hV n,entry _ hn⟩
  · simpa only [V,ite_eq_left rfl] using entry M.empty M.laws.infinity.1.1
  · have hn : M.one ≠ M.empty := by
      intro h
      have hm : M.mem M.empty M.one := (succ_spec (M := M) _ _).mpr (.inr rfl)
      exact M.laws.empty_spec _ (h ▸ hm)
    simpa only [V,ite_eq_right hn] using entry M.one (M.laws.infinity.1.2 _ M.laws.infinity.1.1)

def Point (M : ZFCModel.{u}) (e o f x y k : M.obj) :=
  ∃ t, M.atPair f t k ∧ M.atPair t e x ∧ M.atPair t o y

theorem points (hs : M.CountablePower M.K) :
    ∃ f, (∀ x y, M.mem x M.K → M.mem y M.K →
      ∃ k, M.mem k M.K ∧ Point M M.empty M.one f x y k) ∧
      ∀ x y u v k, Point M M.empty M.one f x y k → Point M M.empty M.one f u v k →
        x = u ∧ y = v := by
  obtain ⟨U,hu,f,hf,hfi,_⟩ := hs
  refine ⟨f,?_,?_⟩
  · intro x y hx hy
    obtain ⟨t,ht,hx',hy'⟩ := two_values (M := M) hx hy
    exact ⟨_,(hf.2 t ((hu _).mpr ht)).1,t,(hf.2 t ((hu _).mpr ht)).2,hx',hy'⟩
  · rintro x y u v k ⟨t,ht,hx,hy⟩ ⟨s,hs,hu',hv⟩
    obtain ⟨ht',ft⟩ := map_entry (M := M) hf ht
    obtain ⟨hs',fs⟩ := map_entry (M := M) hf hs
    obtain rfl := hfi t s ht' hs' (ft.trans fs.symm)
    have hmap := (hu _).mp ht'
    exact ⟨map_unique (M := M) hmap hx hu',map_unique (M := M) hmap hy hv⟩

def Code (M : ZFCModel.{u}) (e o g f x p k : M.obj) :=
  ∃ i, M.atPair g p i ∧ Point M e o f x i k

def Coding (M : ZFCModel.{u}) (P g f : M.obj) :=
  (∀ x p, M.mem x M.K → M.mem p P → ∃ k, M.mem k M.K ∧ Code M M.empty M.one g f x p k) ∧
  ∀ x p y q k, Code M M.empty M.one g f x p k → Code M M.empty M.one g f y q k →
    x = y ∧ p = q

theorem coding {P : M.obj} (hp : M.Equinum P M.K) (hs : M.CountablePower M.K) :
    ∃ g f, Coding M P g f := by
  obtain ⟨g,hg,ig,_⟩ := hp
  obtain ⟨f,hf,inj⟩ := points (M := M) hs
  refine ⟨g,f,?_,?_⟩
  · intro x p hx hP
    obtain ⟨i,hi⟩ := hg.2 p hP
    obtain ⟨k,hk,he⟩ := hf _ _ hx i
    exact ⟨k,hk,_,hi,he⟩
  · rintro x p y q k ⟨i,hp,hi⟩ ⟨j,hq,hj⟩
    obtain ⟨ex,rfl⟩ := inj _ _ _ _ k hi hj
    obtain ⟨hp',gp⟩ := map_entry (M := M) hg hp
    obtain ⟨hq',gq⟩ := map_entry (M := M) hg hq
    exact ⟨ex,ig _ _ hp' hq' (gp.trans gq.symm)⟩

theorem compress {P : M.obj} (h : Coding M P g f) (a : M.obj) :
    ∃ c : Members M (M.power M.K), ∀ x p, M.mem x M.K → M.mem p P →
      (M.atPair a x p ↔ ∃ k, M.mem k c.val ∧ Code M M.empty M.one g f x p k) := by
  have hd : FO M (fun s => ∃ x p, M.atPair (s 1) x p ∧
      Code M (s 2) (s 3) (s 4) (s 5) x p (s 0)) := by
    unfold Code Point
    membership_formula
  obtain ⟨c,hc⟩ := separate hd (push a (push M.empty (push M.one (push g fun _ => f)))) M.K
  refine ⟨⟨c,(M.laws.power_spec _ _).mpr fun _ h' => ((hc _).mp h').1⟩,?_⟩
  intro x p hx hp
  constructor
  · intro h'
    obtain ⟨k,hk,hcode⟩ := h.1 x p hx hp
    exact ⟨k,(hc k).mpr ⟨hk,x,p,h',hcode⟩,hcode⟩
  · rintro ⟨k,hk,hcode⟩
    obtain ⟨y,q,hyq,he⟩ := ((hc _).mp hk).2
    obtain ⟨rfl,rfl⟩ := h.2 _ _ _ _ _ hcode he
    exact hyq

/-- Internal subsets of K, counted as observed from outside the model.
No ambient trace hypothesis occurs in this estimate. -/
theorem internal_count (E : CohenExtension.{u}) :
    #(Members E.extension (E.extension.power E.extension.K)) ≤
      #(Members E.ground (E.ground.power E.ground.K)) := by
  rw [← (E.preserve E.ccc).K]
  obtain ⟨P,hP,hk⟩ := E.size
  obtain ⟨g,f,h⟩ := coding (M := E.ground) hk (E.sequences E.gch)
  let X := Members E.extension (E.extension.power (E.includeGround E.ground.K))
  let C := Members E.ground (E.ground.power E.ground.K)
  let decode (c : C) : Set (Members E.ground E.ground.K) :=
    {x | ∃ p, InG E p ∧ ∃ k, E.ground.mem k c.val ∧
      Code E.ground E.ground.empty E.ground.one g f x.val p k}
  have exists_code (y : X) : ∃ c : C, decode c = trace E E.ground.K y := by
    have hr : represented E E.ground.K (trace E E.ground.K y) :=
      ⟨_,(E.extension.laws.power_spec _ _).mp y.property,fun _ => Iff.rfl⟩
    obtain ⟨a,ha⟩ := (represented_iff E _ _).mp hr
    obtain ⟨c,hc⟩ := compress h a
    refine ⟨c,?_⟩
    rw [← ha]
    exact Set.ext fun x => exists_congr fun p => and_congr_right fun hp =>
      (hc x.val p x.property (cond (E := E) hP hp)).symm
  choose F hF using exists_code
  exact mk_le_of_injective (f := F) fun y z he =>
    trace_injective E _ ((hF y).symm.trans ((congrArg decode he).trans (hF z)))

end IU16410.ModelTrace
