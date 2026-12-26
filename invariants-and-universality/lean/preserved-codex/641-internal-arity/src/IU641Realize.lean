import IU641Limit
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


variable {F s B W K X : M.obj}

theorem record_earlier {i r d : N M} (h : Record M X i r d)
    {j k m : N M} (hj : j < threeN M) (hk : k < threeN M) (l : m < d) :
    digit M (arr M X j) r m ↔ digit M (arr M X k) r m := by
  have eq (a) (ha : a < threeN M) : digit M (arr M X i) r m ↔ digit M (arr M X a) r m := by
    by_cases e : a = i
    · rw [e]
    exact (h.2 a ha e).1 m l
  exact (eq _ hj).symm.trans (eq _ hk)

theorem record_label (c : Chart M F s B) (w : Legal M W) (p : Schedule M F W K)
    (x : Images M F W K X) {n i r d : N M} (l : edge M F W K n ≤ d)
    (u : d < edge M F W K (S n)) (rcd : Record M X i r d) : i = val M W n := by
  apply Classical.byContradiction
  intro ne
  let a := val M W n
  let j := third i a
  obtain ⟨hj,ji,ja⟩ := third_spec i a
  have g := (rcd.2 j hj ji).2
  rw [stabilized c w p x (S n) i _ _ u,stabilized c w p x (S n) j _ _ u,
      staticRow _ _ _ _ _ _ (Ne.symm ne),staticRow _ _ _ _ _ _ ja.symm] at g
  have v : Vary M F W n (stack (val M K) n) r d := ⟨i,j,rcd.1,hj,g⟩
  obtain ⟨m,hm,b,t,hb,ht,f⟩ := c.bound W _ _ _ _ v
  apply f
  have earlier := record_earlier rcd hb ht (tll hm l)
  rw [stabilized c w p x n b _ _ hm,stabilized c w p x n t _ _ hm] at earlier
  exact earlier

theorem record_retained (c : Chart M F s B) (w : Legal M W) (p : Schedule M F W K)
    (x : Images M F W K X) (n : N M) :
    ∃ d, edge M F W K n ≤ d ∧ d < edge M F W K (S n) ∧
      Record M X (val M W n) (val M s n) d := by
  obtain ⟨d,l,u,h,e⟩ := fresh c w p n
  let r := val M s n
  let a := val M W n
  refine ⟨d,l,u,w.1 n,?_⟩
  intro j hj ne
  constructor
  · intro m hm
    rw [stabilized c w p x (S n) _ _ _ (trans hm u),stabilized c w p x (S n) j _ _ (trans hm u)]
    exact Classical.byContradiction fun g => e m hm ⟨a,j,w.1 _,hj,g⟩
  intro f
  rw [stabilized c w p x (S n) _ _ _ u,stabilized c w p x (S n) j _ _ u] at f
  have same (b : N M) : digit M (viewAt M F W K (S n) b) r d ↔
      digit M (viewAt M F W K (S n) j) r d := by
    by_cases v : val M W n = b
    · subst b; exact f
    rw [staticRow _ _ _ _ _ _ v,staticRow _ _ _ _ _ _ ne.symm]
    unfold digit viewAt
    rw [c.silent W n _ b j _ (refl _)]
  obtain ⟨b,t,_,_,g⟩ := h
  exact g ((same b).trans (same t).symm)

theorem realize_on_chart (c : Chart M F s B) (z : M.obj) :
    ∃ T, Three M B T ∧ Encoded M T z := by
  obtain ⟨W,w,h⟩ := spell M z
  obtain ⟨K,p⟩ := c.schedule W
  obtain ⟨X,x⟩ := imageSeq M F W K
  obtain ⟨T,t,l⟩ := images_list c w x
  obtain ⟨D,d⟩ := graph_exists (t:=edge M F W K) (edgeN _ _ _ (Num.norm (V.root M)))
  obtain ⟨L,e⟩ := seq_exists (x:=fun n => tag M X (val M W n))
    (cls1V ((V.const X).rd (by fo)))
  have le (n : N M) : arr M L n = tag M X (val M W n) := seq_read e n
  have inj (i j) : arr M L i = arr M L j ↔ val M W i = val M W j := by
    rw [le,le]
    exact ⟨l.2.1 _ _ (w.1 _) (w.1 _),fun g => by rw [g]⟩
  refine ⟨T,t,X,D,L,l,⟨?_,?_,?_,?_⟩,?_⟩
  · intro n
    rw [d.val_eq,d.val_eq]
    exact ⟨edge_large c w p _,edge_grows c w p _⟩
  · exact fun n g => w.2 n ((inj _ _).mp g)
  · intro n
    obtain ⟨m,a,b,r⟩ := record_retained c w p x n
    refine ⟨_,m,c.large n,?_,_,r,le n⟩
    unfold Band; rw [d.val_eq,d.val_eq]; exact ⟨a,b⟩
  · rintro n r m q b ⟨i,g,rfl⟩
    unfold Band at b
    rw [d.val_eq,d.val_eq] at b
    rw [record_label c w p x b.1 b.2 g,le n]
  · intro n
    exact (h n).trans (not_congr (inj _ _).symm)

/-- Simultaneous in all internally given charts. The graph is fixed
before B, its reduction or the retention function is supplied. -/
theorem x1_on_charts (M : Model.{u}) :
    ∃ J, GraphOn M J (triples M (X1 M)) (X1 M) ∧
      ∀ B F s, M.sub B (X1 M) → Chart M F s B → Colors M (X1 M) J B := by
  obtain ⟨J,g,h⟩ := compressed_graph M
  exact ⟨J,g,fun B F s sub c => h _ sub fun z _ => realize_on_chart c z⟩

end IU641.FO
