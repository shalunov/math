import IU222UniformTag
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {k n i b : N M} {f : Fn M} {P : Real M → Prop}

theorem tagged_cost_up (h : Chart k f) (l : i < pow k) (t : Thin P b) :
    Thin (TaggedCell k f i P) (plus k b) := by
  obtain ⟨U,c,g⟩ := t
  let A := fun w => k ≤ lo w ∧ ∀ r, InCyl r w →
    TaggedCell k f i (stage U b (IU823FO.cut (lo w) k)) r
  let w := (Num.norm (V.root M)).hi
  let r := RV.view (V.last (base M))
  obtain ⟨V,v⟩ := mark_set (fun _ => A)
    (((Num.const _).le w.lo).and (allR ((inCylD r w.up).imp
      (((labelD h r).eq (Num.const _)).and (stageD (RV.const _) (Num.const _)
        (w.up.lo.cut (Num.const _)) (residualD k r))))))
  refine ⟨V,(bound_iff _ _).mpr ?_,?_⟩
  · intro m
    rcases total k m with u|u
    · obtain ⟨j,rfl⟩ := IU821FO.apart u
      have a := taggedCell_card h l (stageR U b j) j
      have d : charge V (plus k b) (plus k j) ≤ charge U b j := by
        apply (hit_count _ _ _).le a (f:=fun i => i) (graph_exists (Num.norm (IU823FO.V.root M)))
          _ (fun _ _ _ _ e => e)
        rintro _ ⟨s,rfl,w,e,y,p⟩
        obtain ⟨z,a⟩ := (v _ _).mp y
        obtain ⟨eq,q⟩ := a s p
        obtain ⟨u,rw⟩ := IU821FO.apart z
        rw [rw,cut_plus] at q
        rw [rw] at e
        exact ⟨s,rfl,eq,stage_mono (drop_add e) _ q⟩
      rw [stretch_assoc,stretch_swap,pow,stretch_assoc,stretch_swap 1]
      exact stretch_mono _ (ll (stretch_mono b d) ((bound_iff _ _).mp c _))
    have a : ∀ x, ¬ IU821FO.Hit V (plus k b) m x := by
      rintro _ ⟨_,_,_,e,z,_⟩
      exact nlt (ll ((v _ _).mp z).1 e) u
    rw [charge,(Card.zero a).value,zero_stretch]; exact zle _
  · rintro s ⟨e,a⟩
    obtain ⟨j,t⟩ := (covered _ _ _).mp (g _ a)
    refine ⟨Cyl s (plus k j),(v _ _).mpr ?_,own _ _⟩
    unfold A
    rw [Cyl,lo_tab,cut_plus]
    refine ⟨leP _ _,fun r u => ?_⟩
    obtain ⟨y,z⟩ := (agree_chart h j s r).mp (agreeCyl u)
    exact ⟨y.symm.trans e,stageL _ _ _ _ _ z t⟩

theorem tagged_cost_down (h : Chart k f) (l : i < pow k)
    (t : Thin (TaggedCell k f i P) (plus k b)) : Thin P b := by
  obtain ⟨U,c,g⟩ := t
  let A := fun w => ∀ r, InCyl r w → stage U (plus k b) (plus k (lo w)) (install (f i) r)
  let w := (Num.norm (V.root M)).hi
  let r := RV.view (V.last (base M))
  obtain ⟨V,v⟩ := mark_set (fun _ => A) (allR ((inCylD r w.up).imp
    (stageD (RV.const _) (Num.const _) ((Num.const _).add w.up.lo)
      (installD (Num.const _) r))))
  refine ⟨V,(bound_iff _ _).mpr ?_,?_⟩
  · intro j
    have a := taggedCell_card h l (stageR V b j) j
    have d : charge V b j ≤ charge U (plus k b) (plus k j) := by
      apply a.subset (hit_count _ _ _)
      rintro _ ⟨s,rfl,y,w,e,z,u⟩
      have q := (v _ _).mp z _ u
      rw [← y,chart_round h] at q
      exact ⟨s,rfl,stage_mono (monoR k e) _ q⟩
    have s := ll (stretch_mono (plus k b) d) ((bound_iff _ _).mp c _)
    rw [comm k b,stretch_assoc,comm k j,pow,stretch_assoc] at s
    exact cancel_stretch s
  intro s a
  have y := chart_install h l s
  have m := g (install (f i) s) ⟨y.1,by rwa [y.2]⟩
  obtain ⟨j,q⟩ := (covered _ _ _).mp m
  refine ⟨Cyl s j,(v _ _).mpr ?_,own _ _⟩
  intro r u
  rw [Cyl,lo_tab]
  apply stageL _ _ _ _ _ _ (stage_mono (leQ _ _) _ q)
  apply (agree_chart h j _ _).mpr
  rw [y.1,y.2,(chart_install h l r).1,(chart_install h l r).2]
  exact ⟨rfl,agreeCyl u⟩

theorem tagged_cost (h : Chart k f) (l : i < pow k) (b : N M) (P : Real M → Prop) :
    Thin (TaggedCell k f i P) (plus k b) ↔ Thin P b :=
  ⟨tagged_cost_down h l,tagged_cost_up h l⟩

def UniformAE (k : N M) (f : Fn M) (n : N M) (P : N M → Real M → Prop) :=
  AE M (fun s => label k f s < n → P (label k f s) (residual k s))

theorem uniform_iff (ad : AD M) (h : Chart k f) (a : n ≤ pow k)
    {Q : N M → Real M → Prop} (d : ChoiceDef M Q) :
    UniformAE k f n Q ↔ AE M (fun r => ∀ i, i < n → Q i r) := by
  have t : Region M (fun s => label k f s < n → Q (label k f s) (residual k s)) :=
    fun r => ((labelD h r).lt (Num.const _)).imp (d (labelD h r) (residualD k r))
  have u : Region M (fun r => ∀ i, i < n → Q i r) := by
    intro Γ A r v
    let i := Num.norm (V.last A)
    exact D.allN ((i.lt (Num.const _)).imp (d i v.up))
  constructor
  · intro v
    apply (raw_law ad u).mpr
    intro b
    let B := fun i r => i < n ∧ ¬Q i r
    have y : ChoiceDef M B := fun i r => (i.lt (Num.const _)).and (d i r).neg
    have m (i j : N M) : Thin (B i) j := by
      by_cases e : i < n
      · apply tagged_cost_down h (tll e a)
        apply ((raw_law ad t).mp v _).sub
        rintro s ⟨c,_,g⟩ z
        rw [c] at z; exact g (z e)
      exact ((raw_law ad t).mp v _).sub fun _ z => (e z.1).elim
    apply (thin_sum ad y (fun i => m i _)).sub
    intro r p
    obtain ⟨i,c⟩ := not_forall.mp p
    exact ⟨i,not_not.mp fun e => c (fun z => (e z).elim),fun z => c (fun _ => z)⟩
  intro v
  have e : Inside (plus k) := graph_exists ((Num.const _).add (Num.norm (V.root M)))
  exact (reindex_ae e (fun _ _ t => cancel t) v).imp fun r z u => z _ u

end IU222FO.Decode
