import IU221Screens
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


variable {U : Real M} {n k b : N M}

def Miss (U : Real M) (d m : N M) (x : Real M) :=
  d ≤ m ∧ ∀ z, stage U 0 m (addBits x (clip d z))

theorem missD (U : Real M) (n : N M) : ChoiceDef M (Miss U n) := by
  intro Γ A i x h v
  apply D.and ((Num.const _).le h)
  apply allR
  exact stageD (RV.const _) (Num.const _) h.up
    (addD v.up (clipD (Num.const _) (RV.view (V.last _))))

theorem miss_screen (U : Real M) (d : N M) : Screen (fun m x => ¬ Miss U d m x) := by
  refine ⟨fun t v => (missD U d t v).neg,fun _ _ h x t v => ?_,fun m => Local.neg ?_⟩
  · exact t ⟨ll v.1 h,fun z => stage_mono h _ (v.2 z)⟩
  · exact fun x y q h => ⟨h.1,fun z => stageL _ _ _ _ _
      (add_move q (fun _ _ => rfl)) (h.2 z)⟩

theorem add_comm (x y : Real M) : addBits x y = addBits y x := by
  apply Real.by_bit
  intro i
  rw [add_bit,add_bit]
  by_cases h : bit x i = bit y i
  · simp [h]
  · simp [h,Ne.symm h]

theorem miss_bound (ad : AD M) (h : Large U b) (near : NearStage U 0 (plus k b) n)
    (m : N M) : stretch (size (Miss U n m) m) k ≤ pow m := by
  have d : Region M (Miss U n m) := fun a => missD U n (Num.const _) a
  rcases total n m with l|lt
  · have loc : Local m (Miss U n m) := fun _ _ q a =>
      ⟨l,fun z => stageL _ _ _ _ _ (add_move q (fun _ _ => rfl)) (a.2 z)⟩
    have low (x : Real M) (_ : Miss U n m x) :
        pow m ≤ stretch (size (fun z => ¬stage U 0 n (addBits z x)) m) b := by
      have gt : pow m < stretch (size (fun z => ¬stage U 0 n z) m) b :=
        tll (closed_gt h m) (stretch_mono _ (size_mono ((closedD U).region _)
          ((closedD U).region _) _ (fun z t p => t (stage_mono l z p))))
      exact ll (.inr gt) (stretch_mono _ (size_translate ((closedD U).region _) m x))
    have count := average (P:=fun x z => ¬stage U 0 n (addBits z x))
      (Q:=fun _ => Tail U 0 n m) (L:=fun _ z => z) (R:=fun x z => addBits x (clip n z))
      ad d loc
      (fun x z => (stageD (RV.const _) (Num.const _) (Num.const _) (addD z x)).neg)
      (fun _ z => tailR _ _ _ _ z)
      (fun _ _ _ g v t => v (stageL _ _ _ _ _
        (add_move (rev (g.mono l)) (fun _ _ => rfl)) t))
      low (fun _ => near_tail near l) (fun _ z => z)
      (fun x z => addD x (clipD (Num.const _) z))
      (fun x z _ t p _ => ⟨t.2 z,fun c => p (by
        rw [add_comm z x]
        exact stageL _ _ _ _ _ (add_move (fun _ _ => rfl) (rev (clip_agree _ _))) c)⟩)
      (fun _ _ _ _ a q => ⟨add_cancel q (clip_move _ a),a⟩)
    rw [stretch_assoc] at count
    exact cancel_stretch count
  · have a : ∀ w, ¬slice (Miss U n m) m w := fun _ ⟨_,_,v⟩ => nlt v.1 lt
    rw [size,(Card.zero a).value,zero_stretch]
    exact zle _

theorem saturation_thin (ad : AD M) (h : Large U b)
    {P : Real M → Prop} (onClosed : ∀ x, ¬OpenAt U 0 x → P x)
    (inv : ∀ x y, RowTail x y → P x → P y) (k : N M) :
    Thin (fun x => ¬P x) k := by
  obtain ⟨n,q⟩ := near_stage U 0 (plus k b)
  obtain ⟨V,v⟩ := screen_code (miss_screen U n)
  obtain ⟨E,e⟩ := mark_set (fun _ w => Mark V 0 w)
    (markD (RV.const V) (Num.const _) (Num.norm (IU823FO.V.root M)).hi)
  have st (m x) : stage E k m x ↔ Miss U n m x := by
    have g := v m x
    simp only [not_not] at g
    rw [← g]
    simp only [stage,e]
  refine ⟨E,(bound_iff _ _).mpr ?_,fun x hx => ?_⟩
  · intro m
    change stretch (size (stage E k m) m) k ≤ _
    rw [show stage E k m = Miss U n m from funext (fun a => propext (st m a))]
    exact miss_bound ad h q m
  · apply Classical.byContradiction
    intro ne
    have avoid (m) : ∃ z, ¬stage U 0 m (addBits x (clip n z)) := by
      apply Classical.byContradiction
      intro u
      apply ne
      apply stage_open (n:=plus m n) _
      apply (st _ _).mpr
      exact ⟨leQ _ _,fun z => stage_mono (leP _ _) _
        (not_not.mp (fun v => u ⟨z,v⟩))⟩
    obtain ⟨z,r⟩ := nested (P:=fun m z => ¬stage U 0 m (addBits x (clip n z)))
      (fun m z => (stageD (RV.const _) (Num.const _) m
        (addD (RV.const _) (clipD (Num.const _) z))).neg)
      (fun _ _ l _ t a => t (stage_mono l _ a))
      (fun _ _ _ l t a => t (stageL _ _ _ _ _
        (add_move (fun _ _ => rfl) (clip_move _ (rev l))) a)) avoid
    exact hx (inv _ _ (add_tail x z n) (onClosed _
      (fun c => ((covered _ _ _).mp c).elim fun i t => r i t)))

theorem conull_of_thin (ad : AD M) {P : Real M → Prop} (d : Region M P)
    (h : ∀ k, Thin (fun x => ¬P x) k) : ConullOn P := by
  let T := fun (_ : N M) x => ¬P x
  have t : ChoiceDef M T := fun _ x => (d x).neg
  obtain ⟨G,g⟩ := real_choice (P:=fun i => Cost (T i) i) ad
    (fun i v => costD t i i v) h
  let l := Num.norm (V.root M)
  obtain ⟨E,e⟩ := mark_set (fun i w => Mark (entry M G i) i w)
    (markD (entryD (V.const _) l.lo) l.lo l.hi)
  refine ⟨E,(small_iff _).mpr ?_,fun x hx => not_not.mp fun v => hx fun i => ?_⟩
  · intro i n
    have eq : Hit E i n = Hit (entry M G i) i n := by funext w; simp only [IU821FO.Hit,e]
    rw [charge,eq]
    exact (bound_iff _ _).mp (g i).1 n
  · obtain ⟨w,m,c⟩ := (g i).2 _ v
    exact ⟨w,(e _ _).mpr m,c⟩

end IU221FO
