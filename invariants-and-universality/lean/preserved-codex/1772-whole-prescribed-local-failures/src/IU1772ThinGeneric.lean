import IU1772ThinCarrier
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem meet_or_avoid (W : Space M) {G : Set P.Conditions} (gen : Generic P G)
    (ha : A ∈ M) :
    ∃ p ∈ G, p.val ∈ A ∨ ∀ q : P.Conditions, P.le q p → q.val ∉ A := by
  have v := (two P.carrier_mem P.order_mem).cons ha
  obtain ⟨R,m,h⟩ := select W P.carrier_mem v
    ((Test.mem input (parameter v 0)).or
      (noTest W (parameter v 1) (parameter v 2) input (fun _ q => q ∈ A)
        (Test.mem Slot.new (parameter v 0).up)))
  have dense (p : P.Conditions) : ∃ q, P.le q p ∧ q.val ∈ R := by
    by_cases ex : ∃ q : P.Conditions, P.le q p ∧ q.val ∈ A
    · obtain ⟨q,k,l⟩ := ex
      exact ⟨_,k,(h _).mpr ⟨q.property,.inl l⟩⟩
    exact ⟨_,P.refl p,(h _).mpr ⟨p.property,.inr (fun _ m l v => ex ⟨⟨_,m⟩,l,v⟩)⟩⟩
  obtain ⟨p,gp,k⟩ := gen.meets m (fun _ l => ((h _).mp l).1) dense
  exact ⟨_,gp,((h _).mp k).2.imp_right (fun b q => b _ q.property)⟩

def Found (M C O A R F p : ZFSet.{u}) :=
  split M p fun u _ => ∃ s ∈ C, pair p s ∈ O ∧ ∃ w ∈ A, pair u w ∈ R ∧ pair s w ∈ F

theorem found_mem (W : Space M) (P Q : InternalForcing M) (fm : F ∈ M) :
    ZFSet.sep (Found M P.carrier P.orderCode Q.carrier Q.orderCode F) P.carrier ∈ M := by
  have v := (((two P.carrier_mem P.order_mem).cons Q.carrier_mem).cons Q.order_mem).cons fm
  exact sep_mem W P.carrier_mem v _
    (splitTest W input (fun p u _ => ∃ s ∈ P.carrier, pair p s ∈ P.orderCode ∧
      ∃ w ∈ Q.carrier, pair u w ∈ Q.orderCode ∧ pair s w ∈ F)
      (Test.someIn W (parameter v 3).up.up
        ((Test.edge W input.up.up.up Slot.new (parameter v 4).up.up.up).and
          (Test.someIn W (parameter v 2).up.up.up
            ((Test.edge W Slot.new.up.up.up Slot.new (parameter v 1).up.up.up.up).and
              (Test.edge W Slot.new.up Slot.new (parameter v 0).up.up.up.up))))))


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
variable (B : GroundZF M)

local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => quotient P₀ U₀ B gu₀
local notation "H₀" => residual P₀ U₀ B gu₀ G
local notation "ori" => original P₀ U₀ B gu₀

theorem fiber_condition (p : (P₀).Conditions) (gp : p ∈ G) : p.val ∈ (Q₀).carrier := by
  obtain ⟨q,b,h⟩ := top_part d₀ hi lbl p
  change p.val ∈ over P₀ U₀ G₀
  exact mem_sep.mpr ⟨p.property,q,⟨p,gp,b,h⟩,b,h⟩

theorem residual_meets (hm : A ∈ N₀) (dense : ∀ p : (Q₀).Conditions,
    ∃ q, (Q₀).le q p ∧ q.val ∈ A) :
    ∃ p ∈ H₀, p.val ∈ A := by
  have gu := gu₀
  obtain ⟨F,fm,_,rd⟩ := reading U₀ B gu (P₀).carrier_mem hm
  obtain ⟨p,gp,hit⟩ := meet_or_avoid (P := P₀) d₀.space gen (found_mem d₀.space P₀ U₀ fm)
  have fp := fiber_condition d₀ hi lbl gen B p gp
  rcases hit with yes|no
  · obtain ⟨r,b,e⟩ := top_part d₀ hi lbl p
    have gr : r ∈ G₀ := ⟨p,gp,b,e⟩
    have ex := (mem_sep.mp yes).2
    unfold Found at ex
    rw [e] at ex
    obtain ⟨_,_,s,sm,k,w,wm,l,j⟩ := split_iff.mp ex
    rw [← e] at k
    have gs : (⟨s,sm⟩ : (P₀).Conditions) ∈ G := gen.upward gp k
    have gw : (⟨w,wm⟩ : (U₀).Conditions) ∈ G₀ := gu.upward gr l
    exact ⟨⟨s,fiber_condition d₀ hi lbl gen B _ gs⟩,gs,(rd _ sm).mpr ⟨_,gw,j⟩⟩
  obtain ⟨s,k,v⟩ := dense ⟨_,fp⟩
  obtain ⟨r,gr,b,e⟩ := (over_iff (P := P₀) (Q := U₀) (G := G₀) |>.mp s.property).2
  obtain ⟨w,gw,j⟩ := (rd _ (ori s).property).mp v
  obtain ⟨u,_,ur,uw⟩ := gu.directed gr gw
  obtain ⟨q,l,eq⟩ := top_lift d₀ hi lbl (ori s) r u e ur
  have le : (P₀).le q p := (P₀).trans l ((le_iff P₀ U₀ B gu (p := s) (q := ⟨_,fp⟩)).mp k)
  apply (no q le ?_).elim
  refine mem_sep.mpr ⟨q.property,?_⟩
  obtain ⟨_,_,_,_,a,am,y,ym,h,_⟩ := (d₀.site_iff hi lbl).mp (ori s).property
  have eb := (pair_inj.mp (e.symm.trans h)).2
  exact ⟨u.val,d₀.space.down (U₀).carrier_mem u.property,b,
    eb.symm ▸ d₀.space.pairing am ym,eq,_,(ori s).property,l,w.val,w.property,uw,j⟩

theorem residual_generic : Generic Q₀ H₀ := by
  have hf := fiber_condition d₀ hi lbl gen B
  constructor
  · obtain ⟨p,hp⟩ := gen.nonempty
    exact ⟨⟨_,hf p hp⟩,hp⟩
  · intro p q gp gq
    obtain ⟨r,gr,l,k⟩ := gen.directed (show ori p ∈ G from gp) (show ori q ∈ G from gq)
    exact ⟨⟨_,hf r gr⟩,gr,(le_iff P₀ U₀ B gu₀).mpr l,(le_iff P₀ U₀ B gu₀).mpr k⟩
  · intro p q gp h
    exact gen.upward (show ori p ∈ G from gp) ((le_iff P₀ U₀ B gu₀).mp h)
  exact fun {_} m _ => residual_meets d₀ hi lbl gen B m

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
