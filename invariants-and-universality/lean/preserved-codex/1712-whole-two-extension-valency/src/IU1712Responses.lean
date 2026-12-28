import IU1712Operations
/-! Responses and counterexamples to actual names, with their original semantic tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

variable {s : Slots J K}
  {A : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}

theorem readPorts (h : NamedPorts S A) : PortCodes g A := by
  intro x
  obtain ⟨w,k,t⟩ := h x
  refine ⟨w,k.1,?_⟩
  intro p _
  obtain ⟨n,a⟩ := t p
  exact ⟨(a g).1 ▸ n.mem G,(a g).2⟩

def Answers (l : Levels r) (s : Slots J K) (w : Plan P l m J) : Prop :=
  ∃ n : Raw, n.get G = packHosts s (fun i => traceSet g r (w.hosts i).bit) ∧
    Code.Family m Ext omega Base K (n.get G) ∧
    ∀ D : Raw, Legal m Ext omega Base Base (D.get G) →
      ∃ (A : Matrix) (a : Accepted l m A) (p : P) (f : Raw),
        let z := w.move A a p
        Trace g r A.bit (D.get G) ∧ S.iso z.q ∈ G ∧
        pair (s.key z.slot) (traceSet g r (w.hosts z.slot).bit) ∈ n.get G ∧
        f.get G = traceSet g r z.f ∧
        MapTest m Ext omega Base (D.get G) Base (traceSet g r (w.hosts z.slot).bit) (f.get G)

include b ac in
theorem respond (hr : 0 < r) (ho : omega ∈ Ext) (hl : Base ∈ S.M)
    {w : Plan P l m J} (h : NamedPlan S s w) : Answers g l s w := by
  obtain ⟨⟨n,t⟩,j,z⟩ := h
  have fr := finiteFrame b.basic g ho
  have hL := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g hl
  have hN := n.mem G
  rw [t g] at hN
  refine ⟨n,t g,?_,?_⟩
  · rw [t g]
    exact packed s _ (fun i => ⟨entry_mem fr.toFrame hN i,
      traceLegal g fr hL (w.typed i) (readPorts g (j i))⟩)
  intro D d
  obtain ⟨A,a,dx,da⟩ := normalGuests b ac g hr ho hl l m _ (D.mem G) d
  obtain ⟨⟨_,_,range'⟩,hits⟩ := z A a dx
  obtain ⟨p,hp⟩ := (range' g).2
  obtain ⟨⟨f,ef⟩,_,good⟩ := hits p
  let y := w.move A a p
  refine ⟨A,a,p,f,da,hp,?_,ef g,?_⟩
  · rw [t g]
    exact ZFSet.mem_range_self (f := fun i => pair (s.key i) (traceSet g r (w.hosts i).bit)) y.slot
  rw [ef g]
  exact readMap g fr hL d.1 (traceShape g _) da (traceSet_trace g _) y.valid (good g)
    ⟨y.q,hp,le_rfl⟩

def Defeats (l : Levels r) (s : Slots J K) (w : Book P l .valency v J)
    (low : ¬ price v .valency ≤ #J) : Prop :=
  ∀ F : Raw, Code.Family .valency Ext omega Base K (F.get G) →
    ∃ (H : J → Matrix) (a : ∀ i, Accepted l .valency (H i)) (p : P) (n : Raw),
      let z := w.down low H a p
      Lists g s (F.get G) H ∧ S.iso z.q ∈ G ∧ n.get G = traceSet g r z.guest.bit ∧
      Legal .valency Ext omega Base Base (n.get G) ∧
      ∀ j ∈ K, ∀ Y, pair j Y ∈ F.get G → ∀ E ∈ Ext,
        ¬ MapTest .valency Ext omega Base (n.get G) Base Y E

include b ac in
theorem defeat (hr : 0 < r) (ho : omega ∈ Ext) (hk : K ∈ S.M) (hl : Base ∈ S.M)
    {w : Book P l .valency v J} {low : ¬ price v .valency ≤ #J}
    (h : NamedDown S s w low) : Defeats g l s w low := by
  intro F fam
  obtain ⟨H,a,d,k⟩ := normalRosters b ac g hr hk hl l s _ (F.mem G) fam
  obtain ⟨⟨_,_,range'⟩,hits⟩ := h H a d
  obtain ⟨p,hp⟩ := (range' g).2
  obtain ⟨⟨n,en⟩,ports',tests⟩ := hits p
  let z := w.down low H a p
  have hL := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g hl
  have legal := traceLegal g (finiteFrame b.basic g ho) hL z.typed (readPorts g ports')
  refine ⟨H,a,p,n,k,hp,en g,by rw [en g];exact legal,?_⟩
  intro j hj Y e E he map
  obtain ⟨i,rfl⟩ := s.onto _ hj
  obtain ⟨_,hy,y⟩ := family_entry fam e
  rw [en g] at map
  have dn := n.mem G
  rw [en g] at dn
  obtain ⟨q,hq,f,valid⟩ := liftMap g b.basic ho hl (genericCollect b g ac hl)
    dn hy he legal.1 y.1 (traceSet_trace g _) (k i Y e) map (tests i) z.q hp
  exact z.bad q hq i f valid

end IU1712.Stock
end
