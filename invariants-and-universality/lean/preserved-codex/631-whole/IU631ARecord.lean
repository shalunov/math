import IU631APad
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000



local notation "cl" => InvariantsUniversality.Chapter6.InternalJ.cls

def pos (n : N M) (r : Real M) (i : M.obj) := pick M.empty fun j =>
  M.mem j n.v ∧ M.mem (cp (asN M i) (asN M j)).v r.v

theorem posV {r : Γ → Real M} {i : Γ → M.obj} (n : N M) (d : RV C r) (u : V C i) :
    V C (fun a => pos n (r a) (i a)) := by
  unfold pos
  apply V.pick (V.const _)
  exact ((V.last _).mem (V.const _)).and
    (((Num.norm u.up).cp (Num.norm (V.last _))).v.mem d.up.v)

theorem posCode (n : N M) (g e : M.obj)
    (h : ∀ i, M.mem i n.v → ∃! j, M.mem j n.v ∧ read M g i = read M e j) :
    ∃ r : Real M, ∀ i, M.mem i n.v → read M e (pos n r i) = read M g i := by
  obtain ⟨C,c⟩ := sep (M:=M) M.omega (p:=fun a =>
    read M g (lo (asN M a)).v = read M e (hi (asN M a)).v) (by fd)
  let r : Real M := ⟨C,fun i hi => ((c _).mp hi).1⟩
  have bit (i j : M.obj) (a : M.mem i n.v) (b : M.mem j n.v) :
      M.mem (cp (asN M i) (asN M j)).v r.v ↔ read M g i = read M e j := by
    let x : N M := ⟨i,nat_sub_omega n i a⟩
    let y : N M := ⟨j,nat_sub_omega n j b⟩
    change M.mem (cp (asN M x.v) (asN M y.v)).v C ↔ read M g x.v = read M e y.v
    rw [asN_v,asN_v,c,asN_v,lo_cp,hi_cp,and_iff_right (cp x y).ok]
  refine ⟨r,?_⟩
  intro i hi
  obtain ⟨j,⟨hj,u⟩,v⟩ := h _ hi
  have eq : pos n r i = j := pick_spec
    (p:=fun k => M.mem k n.v ∧ M.mem (cp (asN M i) (asN M k)).v r.v)
    ⟨hj,(bit i j hi hj).mpr u⟩ (fun k a => v _ ⟨a.1,(bit i k hi a.1).mp a.2⟩)
  rw [eq,u]

def table (n : N M) (K : M.obj) (r : Real M) (X : M.obj) :=
  img M n.v fun i => M.ordered i (M.ordered (cl (column (evenR r) (asN M i)))
    (read M (leastTable n K X) (pos n (oddR r) i)))

theorem tableV {r : Γ → Real M} {x : Γ → M.obj} (n : N M) (K : M.obj)
    (d : RV C r) (w : V C x) : V C (fun a => table n K (r a) (x a)) := by
  unfold table
  apply imgDef (V.const _)
  exact (V.last _).ord ((v_cls (rv_column (rv_even d.up.up.up) (Num.norm (V.last _)))).ord
    ((leastV n K w.up.up.up).rd (posV n (rv_odd d.up.up.up) (V.last _))))

theorem tableE (n : N M) (K : M.obj) (r : Real M) (X w : M.obj) :
    M.mem w (table n K r X) ↔ ∃ i, M.mem i n.v ∧ w = M.ordered i
      (M.ordered (cl (column (evenR r) (asN M i)))
        (read M (leastTable n K X) (pos n (oddR r) i))) :=
  img_mem n.v ((V.root M).ord
    ((v_cls (rv_column (.const _) (Num.norm (V.root M)))).ord
      ((V.const _).rd (posV n (.const _) (V.root M))))) _

theorem encode (hk : M.Ordinal K) (a : InjTuple M n (ProdQ M K) t)
    (s : Size n K X) (sub : ∀ i, M.mem i n.v → M.mem (snd M (read M t i)) X) :
    ∃ r : Real M, table n K r X = t := by
  let E := leastTable n K X
  have e := leastE hk s
  obtain ⟨g,hg,ge⟩ := graph_exists_on n.v (B:=fun _ => True)
    (sndDef ((V.const t).rd (V.root M))) (fun _ _ => trivial)
  have positions (i) (hi : M.mem i n.v) :
      ∃! j, M.mem j n.v ∧ read M g i = read M E j := by
    rw [read_spec hg (ge i hi)]
    have v := sub i hi
    rw [← e.2,ranE] at v
    obtain ⟨j,hj,u⟩ := v
    exact ⟨j,⟨hj,u⟩,fun l hl => e.1.2 _ _ hl.1 hj (hl.2.symm.trans u)⟩
  obtain ⟨r,hr⟩ := posCode n g E positions
  obtain ⟨u,hu,ue⟩ := graph_exists_on n.v (B:=fun _ => True)
    ((V.const M.empty).ord (leftV ((V.const t).rd (V.root M)))) (fun _ _ => trivial)
  obtain ⟨v,hv⟩ := finite_columns n u
  refine ⟨IU823FO.join v r,M.ext _ _ fun p => ?_⟩
  rw [tableE,canonG a.1,even_join,odd_join]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  obtain ⟨q,b,eq,hq,_⟩ := (cart_spec (M:=M) _ _ _).mp (Slot.entry a.1 hi).1
  have u' := read_spec hu (ue i hi)
  rw [eq,leftE] at u'
  have r' := hr i hi
  rw [read_spec hg (ge i hi),eq,sndOp] at r'
  change read M (leastTable n K X) _ = _ at r'
  rw [hv i hi q hq u',r',eq]

end IU631Arbitrary
