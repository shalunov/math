import IU222EventUnits
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q R : Real M → Prop} {k n : N M}

theorem compact_cover (p : Region M P) (l : Local n P) {U : Real M} (a : Envelop P U) :
    ∃ j, n ≤ j ∧ ∀ x, P x → stage U 0 j x := by
  let T := fun i x => (n ≤ i → P x) ∧ ¬stage U 0 i x
  have t : ChoiceDef M T := fun i x => (((Num.const _).le i).imp (p x)).and
    (stageD (RV.const _) (Num.const _) i x).neg
  have u : AntitoneR T := fun i j e x h => ⟨fun v => h.1 (ll v e),
    fun z => h.2 (stage_mono e _ z)⟩
  have v : ∀ i, Local i (T i) := fun i x y e h => ⟨fun g => l _ _ (e.mono g) (h.1 g),
    (stageL _ _ _).neg _ _ e h.2⟩
  apply byContradiction; intro no
  obtain ⟨x,h⟩ := nested t u v (by
    intro i
    have z : ¬ ∀ x, P x → stage U 0 (plus n i) x :=
      fun q => no ⟨_,leP _ _,q⟩
    obtain ⟨x,h⟩ := not_forall.mp z
    exact ⟨x,fun _ => byContradiction (fun e => h (fun a => (e a).elim)),
      fun a => h (fun _ => stage_mono (leQ _ _) _ a)⟩)
  obtain ⟨m,v⟩ := (covered _ _ _).mp (a x ((h n).1 (refl _)))
  exact (h m).2 v

theorem units_local (p : Region M P) (l : Local n P) : units P n = size P n := by
  apply anti
  · obtain ⟨t,h⟩ := exact_mask p n
    have a : Envelop P (finiteOpen t) :=
      fun r u => (finiteOpen_eq _ _ _).mpr ((h.bans l r).mpr u)
    obtain ⟨j,v⟩ := (unit_spec p n).1 _ a
    have e := reaches_later v (leQ n j)
    have c : charge (finiteOpen t) 0 (plus n j) ≤ size P (plus n j) :=
      size_mono (stageR _ _ _) p _ (fun x u => (h.bans l x).mp
        ((finiteOpen_eq _ _ _).mp (stage_open _ u)))
    rw [size_scale p l] at c
    have u := ll e (stretch_mono n c)
    rw [stretch_swap,← stretch_assoc] at u
    exact cancel_stretch u
  apply (earn_iff p _ _).mp
  intro U u
  obtain ⟨m,a,b⟩ := compact_cover p l u
  obtain ⟨j,rfl⟩ := IU821FO.apart a
  have z := size_mono p (stageR _ _ _) (plus n j) b
  rw [size_scale p l] at z
  refine ⟨plus n j,?_⟩
  rw [Reaches,stretch_assoc,stretch_swap]
  exact stretch_mono _ z

theorem units_upper (p : Region M P) (q : Region M Q) (d : Region M R)
    (v : ∀ x, R x → P x ∨ Q x) (k : N M) :
    units R k < plus (S (units P k)) (S (units Q k)) := by
  obtain ⟨_,U,u,y⟩ := unit_spec p k
  obtain ⟨_,W,w,z⟩ := unit_spec q k
  let t := (Num.norm (V.root M)).hi
  obtain ⟨B,c⟩ := mark_set (fun _ i => Mark U 0 i ∨ Mark W 0 i)
    ((markD (RV.const _) (Num.const _) t).or (markD (RV.const _) (Num.const _) t))
  have a : Envelop R B := by
    intro x h
    rcases v x h with g|g
    · obtain ⟨i,r,b⟩ := u x g
      exact ⟨i,(c _ _).mpr (.inl r),b⟩
    obtain ⟨i,r,b⟩ := w x g
    exact ⟨i,(c _ _).mpr (.inr r),b⟩
  obtain ⟨m,h⟩ := (unit_spec d k).1 B a
  have t : charge B 0 m ≤ plus (charge U 0 m) (charge W 0 m) := by
    apply union_count (hit_count _ _ _) (hit_count _ _ _) (hit_count _ _ _)
      (hit_pred _ _ _) (hit_pred _ _ _)
    rintro _ ⟨x,rfl,i,l,r,b⟩
    exact ((c _ _).mp r).imp (fun f => ⟨x,rfl,i,l,f,b⟩) (fun f => ⟨x,rfl,i,l,f,b⟩)
  have u' : stretch (charge U 0 m) k < stretch (S (units P k)) m :=
    (split_lt _ _).resolve_right fun l => y ⟨m,l⟩
  have w' : stretch (charge W 0 m) k < stretch (S (units Q k)) m :=
    (split_lt _ _).resolve_right fun l => z ⟨m,l⟩
  have g := ll h (stretch_mono k t)
  rw [stretch_add] at g
  apply (split_lt _ _).resolve_right
  intro l
  have e := ll (stretch_mono m l) g
  rw [stretch_add] at e
  exact nlt e (tll (strictR _ w') (monoL _ (.inr u')))

theorem units_separate (p : Region M P) (q : Region M Q) (d : Region M R)
    (h : Region M (fun x => P x ∨ Q x)) (l : Local n R)
    (a : ∀ x, P x → R x) (c : ∀ x, Q x → ¬ R x) (k : N M) :
    plus (units P k) (units Q k) ≤ units (fun x => P x ∨ Q x) k := by
  apply (earn_iff h _ _).mp
  intro U v
  obtain ⟨B,y,z⟩ := shrink U 0 0 d l.overt
  obtain ⟨C,w,e⟩ := shrink U 0 0 (P:=fun x => ¬R x) (fun r => (d r).neg) l.neg.overt
  obtain ⟨i,t⟩ := (unit_spec p k).1 B (fun x u => (z x).mpr ⟨v _ (.inl u),a _ u⟩)
  obtain ⟨j,u⟩ := (unit_spec q k).1 C (fun x r => (e x).mpr ⟨v _ (.inr r),c _ r⟩)
  let m := plus i j
  have b : plus (charge B 0 m) (charge C 0 m) ≤ charge U 0 m := by
    let S := fun x => stage B 0 m x ∨ stage C 0 m x
    have o : Region M S := fun r => (stageR _ _ _ r).or (stageR _ _ _ r)
    have s : size S m = plus (charge B 0 m) (charge C 0 m) :=
      size_add (stageR _ _ _) (stageR _ _ _) (stageL _ _ _)
        (fun x r s => ((e x).mp (stage_open _ s)).2 ((z x).mp (stage_open _ r)).2)
        (fun _ => Iff.rfl)
    rw [← s]
    exact size_mono o (stageR _ _ _) _ (fun x f =>
      f.elim (fun g => (y _ _ g).2) (fun g => (w _ _ g).2))
  refine ⟨m,?_⟩
  apply ll _ (stretch_mono k b)
  rw [stretch_add,stretch_add]
  exact sum_mono (reaches_later t (leP i j)) (reaches_later u (leQ i j))

end IU222FO.Decode
