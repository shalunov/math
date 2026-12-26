import IU641Fusion
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


variable {F s B W K X : M.obj}

def Images (M : Model.{u}) (F W K X : M.obj) :=
  ∀ i, arr M X i = read M F (finalArray M W K i)

theorem imageSeq (M : Model.{u}) (F W K : M.obj) : ∃ X, Images M F W K X := by
  obtain ⟨X,h⟩ := seq_exists (x:=fun i => read M F (finalArray M W K i))
    ((V.const F).rd (finalV W K (Num.norm (V.root M))))
  exact ⟨X,seq_read h⟩

theorem stages_agree (c : Chart M F s B) (w : Legal M W) (p : Schedule M F W K)
    (n i r d : N M) (l : d < edge M F W K n) (t : N M) :
    digit M (viewAt M F W K n i) r d ↔ digit M (viewAt M F W K (plus n t) i) r d := by
  have h : d < edge M F W K (plus n t) ∧
      (digit M (viewAt M F W K n i) r d ↔ digit M (viewAt M F W K (plus n t) i) r d) := by
    apply D.ind (r:=fun t => d < edge M F W K (plus n t) ∧
      (digit M (viewAt M F W K n i) r d ↔ digit M (viewAt M F W K (plus n t) i) r d)) _ _ _ t
    · unfold digit
      repeat' first | with_reducible apply edgeN | with_reducible apply viewV | fo2
    · rw [p0]; exact ⟨l,Iff.rfl⟩
    intro j ih
    rw [ps]
    exact ⟨trans ih.1 (edge_grows c w p _),ih.2.trans (p.step _ i _ d ih.1)⟩
  exact h.2

theorem start_converges (M : Model.{u}) (W K : M.obj) (n i j : N M) (h : j < n) :
    read M (start M W n (stack (val M K) n) i) j.v = read M (finalArray M W K i) j.v := by
  rw [seq_read (startSeq _ _ _ _ _),seq_read (finalSeq _ _ _ _),rowStep,finalRow]
  have e : look (cp n (stack (val M K) n)) j = val M K j := look_tab (fnVal M K) h
  simp only [e,h,true_and]

theorem stabilized (c : Chart M F s B) (w : Legal M W) (p : Schedule M F W K)
    (x : Images M F W K X) (n i r d : N M) (l : d < edge M F W K n) :
    digit M (arr M X i) r d ↔ digit M (viewAt M F W K n i) r d := by
  obtain ⟨m,h⟩ := c.cont _ (finalGrid M W K i) (S (plus r d))
  have a := h _ (startGrid M W (plus n m) (stack (val M K) (plus n m)) i)
    (fun j z hj _ => by unfold digit; rw [start_converges _ _ _ _ _ _ (tll hj (leQ _ _))])
    r d (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))
  rw [x i]
  exact a.trans (stages_agree c w p n i r d l m).symm

theorem two_of_three {i j a b : N M} (hi : i < threeN M) (hj : j < threeN M)
    (ha : a < threeN M) (hb : b < threeN M) (ne : i ≠ j) (ab : a ≠ b)
    (ai : a ≠ i) (aj : a ≠ j) (bi : b ≠ i) (bj : b ≠ j) : False := by
  have unique {x y : N M} (hx : x < threeN M) (hy : y < threeN M)
      (x0 : x ≠ 0) (x1 : x ≠ S 0) (y0 : y ≠ 0) (y1 : y ≠ S 0) : x = y :=
    (((cases3 hx).resolve_left x0).resolve_left x1).trans
      (((cases3 hy).resolve_left y0).resolve_left y1).symm
  have z : i = 0 ∨ j = 0 ∨ a = 0 ∨ b = 0 := by
    by_cases e : i = 0
    · exact .inl e
    by_cases f : j = 0
    · exact .inr (.inl f)
    by_cases g : a = 0
    · exact .inr (.inr (.inl g))
    right; right; right
    apply Classical.byContradiction
    intro h
    rcases (cases3 hi).resolve_left e with u|u
    · exact ab (unique ha hb g (u ▸ ai) h (u ▸ bi))
    · rcases (cases3 hj).resolve_left f with v|v
      · exact ab (unique ha hb g (v ▸ aj) h (v ▸ bj))
      · exact ne (u.trans v.symm)
  have tail {u v l : N M} (hu : u < threeN M) (hv : v < threeN M) (hl : l < threeN M)
      (e : u ≠ 0) (f : v ≠ 0) (g : l ≠ 0) (uv : u ≠ v) (ul : u ≠ l) (vl : v ≠ l) : False := by
    by_cases h : u = S 0
    · exact vl (unique hv hl f (h ▸ uv.symm) g (h ▸ ul.symm))
    by_cases k : v = S 0
    · exact ul (unique hu hl e h g (k ▸ vl.symm))
    exact uv (unique hu hv e h f k)
  rcases z with rfl|rfl|rfl|rfl
  · exact tail hj ha hb ne.symm ai bi aj.symm bj.symm ab
  · exact tail hi ha hb ne aj bj ai.symm bi.symm ab
  · exact tail hi hj hb ai.symm aj.symm ab.symm ne bi.symm bj.symm
  · exact tail hi hj ha bi.symm bj.symm ab ne ai.symm aj.symm

theorem final_separate (w : Legal M W) (K : M.obj) {i j : N M} (hi : i < threeN M)
    (hj : j < threeN M) (ne : i ≠ j) : ¬ E1 M (finalArray M W K i) (finalArray M W K j) := by
  rintro ⟨n,h⟩
  have absent (r : N M) (l : n ≤ r) : val M W r ≠ i ∧ val M W r ≠ j := by
    have e := h r l
    rw [seq_read (finalSeq _ _ _ _),seq_read (finalSeq _ _ _ _),finalRow,finalRow] at e
    constructor
    · intro g
      rw [ite_eq_left g,ite_eq_right (g.symm ▸ ne)] at e
      exact singleton_ne_empty _ e
    · intro g
      rw [ite_eq_left g,ite_eq_right (g.symm ▸ ne.symm)] at e
      exact singleton_ne_empty _ e.symm
  obtain ⟨a,b⟩ := absent n (refl _)
  obtain ⟨u,v⟩ := absent _ (le_of_lt (next n))
  exact two_of_three hi hj (w.1 n) (w.1 (S n)) ne (w.2 n) a b u v

theorem images_list (c : Chart M F s B) (w : Legal M W) (x : Images M F W K X) :
    ∃ T, Three M B T ∧ ListOf M X T := by
  have mem (i) : M.mem (arr M X i) (grid M) := (x i).symm ▸ c.graph.2 _ (finalGrid M W K i)
  have good (i) : M.mem (tag M X i) B := by
    unfold tag; rw [x]; exact c.target _ (finalGrid M W K i)
  have inj (i j) (hi : i < threeN M) (hj : j < threeN M) (e : tag M X i = tag M X j) : i = j := by
    have t : M.mem (arr M X j) (tag M X j) :=
      (cls1_spec _ _ _).mpr ⟨mem j,0,fun _ _ => rfl⟩
    rw [← e] at t
    have a := ((cls1_spec _ _ _).mp t).2
    rw [x i,x j] at a
    exact Classical.byContradiction fun k =>
      final_separate w K hi hj k (c.reflects _ _ (finalGrid _ _ _ _) (finalGrid _ _ _ _) a)
  obtain ⟨a,b,d⟩ := small3 M
  refine ⟨_,⟨_,_,_,good 0,good (S 0),good (S (S 0)),fun e => sn _ (inj _ _ a b e).symm,
    fun e => sn _ (inj _ _ a d e).symm,fun e => ne_of_lt (next _) (inj _ _ b d e),rfl⟩,
    fun i _ => mem i,inj,?_⟩
  intro q
  rw [triple_mem]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,a,rfl⟩
    · exact ⟨_,b,rfl⟩
    · exact ⟨_,d,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    rcases cases3 hi with rfl|rfl|rfl <;> simp

end IU641.FO
