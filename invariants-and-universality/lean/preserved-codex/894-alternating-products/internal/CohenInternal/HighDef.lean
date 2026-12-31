import CohenInternal.High
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

variable {Y : Γ → Real M → Prop}

theorem typicalD (w : Num C I)
    (d : D C.up.up (fun z => Y z.1.1 (view M z.2))) :
    D C (fun z => Typical (I z) (Y z)) := by
  apply usuallyD
  exact (inCylD (RV.view (V.last C.up)) w.up.up).imp d

theorem highDrawD (W : Real M) (i : Num C I) (w : Num C J)
    (d : D C.up.up (fun z => Y z.1.1 (view M z.2)))
    (f : D C.up.up.up (fun z => Y z.1.1.1 (view M z.2))) :
    D C (fun z => HighDraw W (I z) (J z) (Y z)) := by
  let a := (bitD (RV.const W) i).eq (Num.const 1)
  exact (a.imp (relativeD (Y:=Y) w f)).and (a.neg.imp (typicalD (Y:=Y) w d))

theorem highMemD (W : Real M) (n : Num C I) (u : Num C J) (x : V C F) :
    D C (fun z => High W (I z) (J z) (fun T => M.mem T (F z))) := by
  apply D.ex
  let g := V.last C
  apply D.and ((V.const M.empty).mem (cutD g (Num.const 0)))
  apply D.and
  · apply D.allN
    let i := Num.norm (V.last C.up)
    apply D.imp (i.lt n.up.up)
    apply D.all
    let t := V.last C.up.up
    apply D.imp (t.mem (cutD g.up.up i.up))
    let b := cutD g.up.up i.up.s
    apply highDrawD W i.up (u.up.up.up.look i.up)
    · exact (pushD t.up.up i.up.up.up (RV.view (V.last _))).mem b.up.up
    exact (pushD t.up.up.up i.up.up.up.up (RV.view (V.last _))).mem b.up.up.up
  apply D.all
  let t := V.last C.up
  exact (t.mem (cutD g.up n.up.up)).imp (t.mem x.up.up)

theorem fullNotMemD (W : Real M) (n : Num C I) (x : V C F) :
    D C (fun z => Full W (I z) (fun T => ¬M.mem T (F z))) := by
  apply D.ex
  let g := V.last C
  apply D.and ((V.const M.empty).mem (cutD g (Num.const 0)))
  apply D.and
  · apply D.allN
    let i := Num.norm (V.last C.up)
    apply D.imp (i.lt n.up.up)
    apply D.all
    let t := V.last C.up.up
    exact (t.mem (cutD g.up.up i.up)).imp (childrenD W i.up t (cutD g.up.up i.up.s))
  apply D.all
  let t := V.last C.up
  exact (t.mem (cutD g.up n.up.up)).imp (t.mem x.up.up).neg

theorem Full.restrict (h : Full W n E) : Full W n (fun T => M.mem T (Nodes M) ∧ E T) := by
  obtain ⟨H,b,c,g⟩ := h
  let i := Num.norm (V.root M)
  obtain ⟨U,u⟩ := seq_exists M (f:=fun j => cap M (Nodes M) (cut H j))
    (capD (V.const _) (cutD (V.const H) i))
  have s (j) (T) : M.mem T (cut U j) ↔ M.mem T (Nodes M) ∧ M.mem T (cut H j) := by
    rw [cut,u,cap_iff]
  refine ⟨U,(s _ _).mpr ⟨(M.power_spec _ _).mpr (fun _ t => (M.empty_spec _ t).elim),b⟩,?_,?_⟩
  · intro j l T t
    exact (c j l T ((s _ _).mp t).2).mono fun r v => (s _ _).mpr ⟨push_bound _ _ _,v⟩
  intro T t
  obtain ⟨x,y⟩ := (s _ _).mp t
  exact ⟨x,g _ y⟩

end CohenWords.Internal
