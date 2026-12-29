import RR.ModelConsumerOpenMass

/-! An open presentation of the positive information of a random point.
All finite boxes are indexed independently of the target. A separate
neighborhood table requires the target's first j positive answers. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.OpenMass
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x : Γ → Real M}
variable {X Y Z U V W b : Real M} {e d m n a t u v r : N M}

def draw (W : Real M) (e : N M) (x : Real M) :=
  tape (fun i => if OpenAt W (cp e i) x then 1 else 0)

theorem drawD (W : Real M) (g : Num A i) (u : RV A x) :
    RV A (fun z => draw W (i z) (x z)) := by
  apply FnV.tape
  exact Num.cond (openD (RV.const _) (g.up.cp (Num.norm (V.last A))) u.up)
    (Num.const _) (Num.const _)

theorem draw_spec (W : Real M) (e : N M) (x : Real M) (i : N M) :
    bit (draw W e x) i = 1 ↔ OpenAt W (cp e i) x := by
  have d : Inside (fun j => if OpenAt W (cp e j) x then (1:N M) else 0) :=
    graph_exists (Num.cond (openD (RV.const _)
      ((Num.const _).cp (Num.norm (V.root M))) (RV.const _)) (Num.const _) (Num.const _))
  rw [draw,d.bit_tape]
  by_cases h : OpenAt W (cp e i) x <;> simp [h,Ne.symm nz]

/-- A model-finite conjunction of definable open events is open. -/
theorem finite_open {P : N M → Real M → Prop} (d : ChoiceDef M P)
    (h : ∀ i, Overt (P i)) (n : N M) :
    Overt (fun x => ∀ i, i < n → P i x) := by
  intro x a
  let Q := fun i m => ∀ y, Agree x y m → P i y
  have b : SeqDef M Q := by
    intro Γ A i m u v
    apply allR
    let y := RV.view (V.last A)
    exact (agreeD (RV.const x) y v.up).imp (d u.up y)
  obtain ⟨w,c⟩ := finite_witness b n (fun i l => h i x (a i l))
  obtain ⟨m,v⟩ := finite_bound (f:=look w) (graph_exists (by fw)) n
  exact ⟨m,fun y e i l => c i l y (e.mono (v i l))⟩

def Catalog (W U : Real M) :=
  ∀ e w x, OpenAt U (cp e w) x ↔ Shows w (draw W e x)

theorem catalog (W : Real M) : ∃ U, Catalog W U := by
  let F := fun i x => Shows (hi i) (draw W (lo i) x)
  have d : ChoiceDef M F := fun i x => showsD i.hi (drawD W i.lo x)
  have a (z) : Overt (F z) := by
    apply finite_open (P:=fun i x => bit (draw W (lo z) x) (look (hi z) i) = 1)
    · exact fun i x => (bitD (drawD W (Num.const _) x) ((Num.const _).look i)).eq (Num.const _)
    intro i
    simp only [draw_spec]
    exact openO _ _
  obtain ⟨U,b⟩ := open_code d a
  exact ⟨U,fun e w x => by simp only [b,F,hi_cp,lo_cp]⟩

def Close (Z Y : Real M) (j : N M) :=
  ∀ i, i < j → bit Z i = 1 → bit Y i = 1

theorem closeD (Z : Real M) (d : RV A x) (a : Num A i) :
    D A (fun z => Close Z (x z) (i z)) := by
  apply D.allN
  let y := Num.norm (V.last A)
  exact (y.lt a.up).imp (((bitD (RV.const Z) y).eq (Num.const 1)).imp
    ((bitD d.up y).eq (Num.const _)))

def Neighborhoods (W Z V : Real M) :=
  ∀ j e x, OpenAt V (cp j e) x ↔ Close Z (draw W e x) j

theorem neighborhoods (W Z : Real M) : ∃ V, Neighborhoods W Z V := by
  let F := fun i x => Close Z (draw W (hi i) x) (lo i)
  have d : ChoiceDef M F := fun i x => closeD Z (drawD W i.hi x) i.lo
  have a (z) : Overt (F z) := by
    apply finite_open (P:=fun i x => bit Z i = 1 → bit (draw W (hi z) x) i = 1)
    · exact fun i x => ((bitD (RV.const Z) i).eq (Num.const _)).imp
        ((bitD (drawD W (Num.const _) x) i).eq (Num.const _))
    intro i x h
    by_cases c : bit Z i = 1
    · obtain ⟨n,u⟩ := openO W _ x ((draw_spec _ _ _ _).mp (h c))
      exact ⟨n,fun y v _ => (draw_spec _ _ _ _).mpr (u _ v)⟩
    exact ⟨0,fun _ _ e => (c e).elim⟩
  obtain ⟨V,b⟩ := open_code d a
  exact ⟨V,fun j e x => by simp only [b,F,hi_cp,lo_cp]⟩

theorem fits (w : N M) :
    ∃ j, ∀ i, j ≤ i → ∀ X Y : Real M, Shows w X → Close X Y i → Shows w Y := by
  obtain ⟨m,b⟩ := finite_bound (f:=look w) (graph_exists (by fw)) (lo w)
  exact ⟨S m,fun i h _ _ u c a l => c _ (tll (ltS.mpr (b a l)) h) (u a l)⟩

theorem consistent_draw (W : Real M) (e : N M) (i n : N M)
    (h : ∀ x, Coordinates (draw W e x)) (x : Real M) :
    bit (draw W e x) (compareAt i 1 1 n) = 1 →
      bit (draw W e x) (compareAt i 0 1 n) = 1 → False :=
  (h x).separate i 1 n

end RR.Internal.OpenMass
