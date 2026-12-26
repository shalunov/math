import IU641Trigger
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def top (M : Model.{u}) (t : N M) (z : M.obj) := read M (arm M 0 t z) M.empty

theorem top_bit (M : Model.{u}) (z : M.obj) (i : N M) :
    (M.mem i.v (top M 0 z) ↔ M.mem (cp 0 i).v z) ∧
    (M.mem i.v (top M 1 z) ↔ M.mem (cp 1 i).v z) := by
  have a := arm_bit M 0 0 z 0 i
  have b := arm_bit M 0 1 z 0 i
  have u : (1 : N M) ≠ 0 := sn _
  simp only [slot,lt0,u,or_false,ite_false,ite_true,ev0,cut0] at a b
  exact ⟨a,b⟩

theorem top_real (M : Model.{u}) (t : N M) (z : M.obj) : M.mem (top M t z) (cantor M) :=
  ((space_spec _ _ _).mp (arm_grid M 0 t z)).2 0

theorem top_eq {z u : M.obj} (h : E0 M z u) (t : N M) : cls M (top M t z) = cls M (top M t u) :=
  (cls_eq (top_real _ _ _)).mpr (((cls3_eq (arm_grid _ _ _ _)).mp (arm_eq h 0 t)) 0)

def SeparateAt (n t : N M) :=
  ∃ i, n ≤ i ∧ cp 0 i < lo t ∧ cp 1 i < lo t ∧ look t (cp 0 i) ≠ 0 ∧ look t (cp 1 i) = 0

theorem split_dense (n w : N M) : ∃ t, Pre w t ∧ SeparateAt n t := by
  let i := plus n (lo w)
  let a := cp 0 i
  let b := cp 1 i
  let l := S (plus a b)
  let f (j : N M) := if j = a then (S (0 : N M)) else 0
  have g : Inside f := graph_exists (by unfold f; fd)
  have ea : lo w ≤ a := ll (leQ _ _) (cpR _ _)
  have eb : lo w ≤ b := ll (leQ _ _) (cpR _ _)
  have ha : a < l := ltS.mpr (leP _ _)
  have hb : b < l := ltS.mpr (leQ _ _)
  have e : lo (put w (tab l f)) = l := by
    rw [size_put,stop,lo_tab,ite_eq_left (llt ea ha)]
  refine ⟨_,prePut w (tab l f),i,leP _ _,e.symm ▸ ha,e.symm ▸ hb,?_,?_⟩
  · rw [look_put (w:=w) (t:=tab l f) (i:=a) (e.symm ▸ ha),ite_eq_right (nlt ea),look_tab g ha]
    unfold f; rw [ite_eq_left rfl]; exact sn _
  · rw [look_put (w:=w) (t:=tab l f) (i:=b) (e.symm ▸ hb),ite_eq_right (nlt eb),look_tab g hb]
    have ne : b ≠ a := fun z => sn _ (cp_inj z).1
    unfold f; rw [ite_eq_right ne]

theorem different_tops (M : Model.{u}) :
    ∃ D, M.mem D (largeSets M) ∧ ∀ z, M.mem z D → ¬ E0 M (top M 0 z) (top M 1 z) := by
  obtain ⟨r,e⟩ := sep M.omega (p:=fun y => SeparateAt (lo (asN M y)) (hi (asN M y)))
    (by unfold SeparateAt; fw)
  have eq (n t : N M) : M.mem (cp n t).v r ↔ SeparateAt n t := by
    rw [e,and_iff_right (N.ok _),asN_v,lo_cp,hi_cp]
  have dense : DenseCode M r := by
    intro n w
    obtain ⟨t,p,g⟩ := split_dense n w
    exact ⟨_,p,(eq _ _).mpr g⟩
  obtain ⟨D,h⟩ := sep (cantor M) (p:=Through M r) (by unfold Through; fw)
  refine ⟨D,(large_spec _ _).mpr ⟨fun _ g => ((h _).mp g).1,r,
    (M.power_spec _ _).mpr (fun _ g => ((e _).mp g).1),dense,fun _ a b => (h _).mpr ⟨a,b⟩⟩,?_⟩
  rintro z hz ⟨n,f⟩
  obtain ⟨t,l,u⟩ := ((h _).mp hz).2 n
  obtain ⟨i,g,a,b,p,q⟩ := (eq _ _).mp l
  have m := f i g
  rw [(top_bit M z i).1,(top_bit M z i).2,u _ a,u _ b] at m
  exact m.mp p q

end IU641.FO
