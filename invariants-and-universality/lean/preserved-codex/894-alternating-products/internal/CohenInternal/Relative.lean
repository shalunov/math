import CohenInternal.RelativeBound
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

open Reading Listing.Lottery

theorem Relative99.many (h : Relative99 P₁ w) : Many w P₁ := by
  obtain ⟨U,k,f,b⟩ := h
  let z := (Num.norm (V.root M)).hi
  obtain ⟨B,d⟩ := mark_set (fun _ v => lo w ≤ lo v ∧ InCyl (sample v) w ∧
    stage U 0 (lo v) (sample v)) (((Num.const _).le z.lo).and
      ((inCylD (sampleD z) (Num.const _)).and
        (stageD (RV.const _) (Num.const _) z.lo (sampleD z))))
  refine ⟨B,(bound_iff _ _).mpr fun n => ?_,?_⟩
  · by_cases l : lo w ≤ n
    · have t : charge B (S (lo w)) n ≤ amt (stage U 0 n) (sample w) (lo w) n := by
        apply (hit_count _ _ _).subset (size_card (blockR (stageR _ _ _) _ _) _)
        rintro _ ⟨x,rfl,v,y,m,t⟩
        obtain ⟨a,r,s⟩ := (d _ _).mp m
        have e := (sample_mem v).same t
        exact ⟨x,rfl,(sample_mem w).same (r.transfer (e.mono a)),
          stage_mono y _ (stageL _ _ _ _ _ e s)⟩
      exact ll (stretch_mono _ t) (half_fraction U w k (b _ l) l)
    have c : charge B (S (lo w)) n = 0 := by
      apply Card.value
      apply Card.zero
      rintro _ ⟨_,_,_,y,m,_⟩
      exact l (ll ((d _ _).mp m).1 y)
    rw [c,zero_stretch];exact zle _
  rintro x ⟨v,t⟩
  have g : OpenAt U 0 x := not_not.mp (fun y => t (f x ((sample_mem w).same v) y))
  obtain ⟨n,r⟩ := (covered _ _ _).mp g
  let q := plus (lo w) n
  have a := agreeCyl (sample_mem (Cyl x q))
  refine ⟨_,(d _ _).mpr ?_,own x q⟩
  rw [show lo (Cyl x q) = q from lo_tab _ _]
  exact ⟨leP _ _,v.transfer (a.mono (leP _ _)),stageL _ _ _ _ _ a (stage_mono (leQ _ _) x r)⟩

variable {x y : Γ → Real M}
theorem localMassD (b : RV C x) (r : RV C y) (u : Num C I) (n : Num C J) :
    Num C (fun z => amt (stage (x z) 0 (J z)) (y z) (I z) (J z)) := by
  apply countD (P:=fun z => slice (onBlock (stage (x z) 0 (J z)) (y z) (I z)) (J z))
  apply D.exR
  let w := (Num.norm (V.last C)).up
  let a := RV.view (V.last C.up)
  exact (w.eq (cylD a n.up.up)).and ((agreeD r.up.up a u.up.up).and
    (stageD b.up.up (Num.const _) n.up.up a))

variable {Y : Γ → Real M → Prop}
theorem relativeD (w : Num C I)
    (d : D C.up.up.up (fun z => Y z.1.1.1 (view M z.2))) :
    D C (fun z => Relative99 (Y z) (I z)) := by
  apply D.exR;apply D.exN
  let u := (RV.view (V.last C)).up.up
  let k := (Num.norm (V.last C.up)).up
  let a := (sampleD w).up.up.up
  let m := w.lo.up.up.up
  apply D.and
  · apply allR
    let x := RV.view (V.last C.up.up)
    exact (agreeD a x m).imp ((openD u (Num.const _) x).neg.imp d)
  apply D.allN
  let n := Num.norm (V.last C.up.up)
  let b := amtD (univR M) a m n
  let c := timesD (Num.const (factor100 M)) (localMassD u a m n)
  exact (m.le n).imp (((stretchD c k).add b).le (stretchD b k))

end CohenWords.Internal
