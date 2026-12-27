import SliceGraph
import SliceKeys
namespace IU872.ZF.To823
open IU823FO
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
variable {p q : Fn (face z)} {x y a b s : X} {n : N (face z)}

theorem graph_app (g : Graph p x) (i : N (face z)) (v : X) :
    z.ops.App x i.v v ↔ v = (p i).v := by
  constructor
  · intro h
    obtain ⟨j,e⟩ := (g _).mp h
    obtain ⟨u,w⟩ := op_inj (M:=face z) e
    obtain rfl := N.ext u
    exact w
  · rintro rfl
    exact (g _).mpr ⟨i,rfl⟩

theorem graph_fun (g : Graph p x) : E x (z.model.space z.ops.N z.ops.N) := by
  apply z.model.space_iff.mpr
  constructor
  · intro t ht
    obtain ⟨i,rfl⟩ := (g _).mp ht
    exact ⟨_,_,i.ok,(p i).ok,rfl⟩
  · intro j hj
    let i : N (face z) := ⟨j,hj⟩
    exact ⟨_,(p i).ok,(graph_app z g i _).mpr rfl,fun v => (graph_app z g i v).mp⟩

theorem pref_eval (g : Graph p x) (u : z.ops.Pref n.v x a)
    {i : N (face z)} (hi : i < n) : val (face z) a i = p i := by
  have k : z.ops.App a i.v (p i).v :=
    (u _).mpr ⟨_,_,hi,(graph_app z g i _).mpr rfl,rfl⟩
  have f := z.model.pref_fun n.ok (graph_fun z g) u
  have e : read (face z) a i.v = (p i).v :=
    pick_spec (p:=(face z).atPair a i.v) k (fun _ e => z.model.app_unique f e k)
  unfold IU823FO.val
  rw [e,asN_v]

theorem pref_cut (g : Graph p x) (u : z.ops.Pref n.v x a) : Cut n a := by
  intro t
  constructor
  · intro ht
    obtain ⟨j,v,hj,jv,rfl⟩ := (u _).mp ht
    let i : N (face z) := ⟨j,(z.model.nat_props n.ok).1 _ hj⟩
    refine ⟨i,hj,?_⟩
    rw [pref_eval z g u (show i < n from hj),(graph_app z g i _).mp jv]
    rfl
  · rintro ⟨i,hi,rfl⟩
    rw [pref_eval z g u hi]
    exact (u _).mpr ⟨_,_,hi,(graph_app z g i _).mpr rfl,rfl⟩

theorem pref_past (gx : Graph p x) (gy : Graph q y)
    (u : z.ops.Pref n.v x a) (v : z.ops.Pref n.v y b) :
    past a b n = history p q n := by
  have e : past a b n = past x y n := by
    apply (past_eq _ _ _ _ _).mpr
    intro i hi
    exact ⟨(pref_eval z gx u hi).trans (gx.val_eq _).symm,
           (pref_eval z gy v hi).trans (gy.val_eq _).symm⟩
  rw [e]
  unfold past
  rw [gx.fun_eq,gy.fun_eq]

theorem play_policy {second : Bool} (hs : z.ops.Strat second s)
    (gx : Graph p x) (gy : Graph q y) (n : N (face z)) :
    ∃ v : N (face z),
      policy second s (if second then cp (cp n (history p q n)) (p n)
                                 else cp n (history p q n)) = v ∧
      (if second then z.ops.Decide true s x y n.v v.v
                 else z.ops.Decide false s y x n.v v.v) := by
  obtain ⟨a,ha,fa⟩ := z.model.pref_exists n.ok (graph_fun z gx)
  obtain ⟨b,hb,fb⟩ := z.model.pref_exists n.ok (graph_fun z gy)
  have leg : z.ops.Legal second (pos second a b (p n)) := by
    cases second
    · exact ⟨_,_,_,_,n.ok,fa,fb,(p n).ok,rfl⟩
    · exact ⟨_,_,_,_,n.ok,fb,fa,(p n).ok,rfl⟩
  obtain ⟨v,hv,sv,uniq⟩ := hs.2 _ leg
  let w : N (face z) := ⟨v,hv⟩
  refine ⟨w,?_,?_⟩
  · have k : (if second then cp (cp n (history p q n)) (p n)
          else cp n (history p q n)) = key second n a b (p n) := by
      unfold key
      rw [pref_past z gx gy ha hb]
    rw [k]
    have ca := pref_cut z gx (n:=n) ha
    have cb := pref_cut z gy (n:=n) hb
    refine pick_spec (p:=assigns (M:=face z) second s (key second n a b (p n))) (y:=w) ⟨n,a,b,p n,ca,cb,rfl,sv⟩ ?_
    rintro t ⟨m,a',b',w',aa,bb,e,st⟩
    rw [← pos_eq ca cb aa bb e] at st
    exact N.ext (uniq _ st)
  · cases second
    · exact ⟨a,b,(q n).v,ha,hb,(graph_app z gy n _).mpr rfl,sv⟩
    · exact ⟨b,a,(p n).v,hb,ha,(graph_app z gx n _).mpr rfl,sv⟩

end
end IU872.ZF.To823
