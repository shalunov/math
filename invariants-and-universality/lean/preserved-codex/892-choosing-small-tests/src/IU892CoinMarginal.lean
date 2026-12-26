import IU892Readout
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
namespace IU892Transfer
universe u
section
open IU823FO IU821FO
theorem pow_above {M : Model.{u}} (d : N M) : d < pow d := by
  apply D.ind (r:=fun n => n < pow n) _ _ _ d
  · let i := Num.norm (V.root M)
    exact i.lt (stretchD (Num.const 1) i)
  · exact pow_pos 0
  · intro n ih
    change S n < stretch 1 (S n)
    rw [stretch_s]
    apply llt (Sle.mpr ih)
    have h := strictR (pow n) (pow_pos n)
    rw [p0] at h
    exact h
end
open IU.SmallTests
open IU823FO (N cp Num FnV RV)
open IU821FO (OpenAt AllOpen stage charge stretch pow Hit Cyl)
variable {X : Type u} [L.Structure X] {w c mu a : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw
local notation "Tape" => IU823FO.Real B

/-- Fair product law expressed by its finite marginal distributions.
For any internally listed subset of the level-n binary words of size m,
a union of those cylinders has dyadic lower cut i/2^j iff i·2^n < m·2^j.
No mention of null sets, determinacy, open codes, or selections. -/
def Fair (mu c : X) := Probability mu c w ∧
  ∀ (n m : N B) (P : N B → Prop), IU821FO.Card P m → (∀ v, P v → IU821FO.Level n v) →
    ∀ a, Region c (fun x => P (Cyl (bits Z hw x) n)) a →
      ∀ i j : N B, PositiveAt mu a i.v (pow j).v ↔ stretch i n < stretch m j

theorem rat_one (d : N B) :
    RatLess (1 : N B).v (pow d).v (1 : N B).v d.v := by
  let o := (1 : N B).v
  have h : d.v ∈ₘ (pow d).v := pow_above d
  obtain ⟨A,hA⟩ := Z.product o d.v
  obtain ⟨T,hT⟩ := Z.product o (pow d).v
  have sub : Sub A T := by
    intro z hz
    obtain ⟨x,y,hx,hy,e⟩ := (hA z).mp hz
    exact hT.get hx (hw.transitive Z (pow d).ok d.v h y hy) e
  obtain ⟨f,g,e⟩ := Z.makeMap A T (fun v => v sndV = v fstV) (D.eq _ _)
    (fun z hz => ⟨z,⟨sub _ hz,rfl⟩,fun _ t => t.2⟩)
  change ∀ x y, Get f x y → y = x at e
  obtain ⟨z,hz⟩ := Z.op (0 : N B).v d.v
  have ho : (0 : N B).v ∈ₘ o := IU823FO.next (0 : N B)
  refine ⟨A,T,hA,hT,f,g,fun x y t a b => (e x t a).symm.trans (e y t b),
    z,hT.get ho h hz,?_⟩
  intro x hx
  have xA := g.1.domain hx
  rw [← e _ _ hx] at xA
  obtain ⟨_,i,_,hi,hp⟩ := (hA z).mp xA
  exact Z.irrefl _ ((hp.inj hz).2 ▸ hi : d.v ∈ₘ d.v)

theorem dyadic_null (hm : Probability mu c w) (ha : BorelSet a c w)
    (h : ∀ j : N B, ¬ PositiveAt mu a (1 : N B).v (pow j).v) :
    NullBorel mu a c w := by
  apply null_of_budgets Z hw hm ha
  intro d hd _ o ho hp
  rw [uniq_one Z hw ho] at hp
  obtain ⟨r,hr,g⟩ := hp
  let i : N B := ⟨d,hd⟩
  have code : RatCode (1 : N B).v (pow i).v w :=
    ⟨(1 : N B).ok,(pow i).ok,(0 : N B).v,IU821FO.pow_pos i⟩
  obtain ⟨_,_,_,cuts,_⟩ := hm
  exact h i ⟨r,hr,(cuts _ _ hr).2.1 _ _ _ _ code g (rat_one Z hw i)⟩

theorem stage_family (E : Tape) (j : N B) :
    Family B (fun n x => stage E j n (bits Z hw x)) :=
  fun i x => IU821FO.stageD (RV.const E) (Num.const j) i (FnV.rd x).tape

theorem stage_borel (hc : CantorSpace c w) (E : Tape) (j n : N B)
    (h : Region c (fun x => stage E j n (bits Z hw x)) a) : BorelSet a c w := by
  obtain ⟨b,hb,hc⟩ := hc
  refine DMeasure.Level.borel Z hw hb hc n.ok ⟨fun x hx => ((h x).mp hx).1,?_⟩
  intro s hs x y hx hy hsx hsy
  obtain ⟨hxc,t⟩ := (h x).mp hx
  exact (h y).mpr ⟨hy,IU821FO.stageL E j n _ _
    (sub_agree Z hw ((hc x).mp hxc) ((hc y).mp hy) hb n hs hsx hsy) t⟩

theorem stage_bound (hm : Fair Z hw mu c) {E : Tape} (hE : IU821FO.Small E)
    (j n : N B) (h : Region c (fun x => stage E j n (bits Z hw x)) a) :
    ¬ PositiveAt mu a (1 : N B).v (pow j).v := by
  have r : Region c (fun x => Hit E j n (Cyl (bits Z hw x) n)) a := by
    intro x
    refine (h x).trans (and_congr_right fun _ => ?_)
    exact ⟨fun p => ⟨_,rfl,p⟩,IU821FO.from_slice (IU821FO.stageL E j n)⟩
  intro g
  have gt := (hm.2 n (charge E j n) (Hit E j n) (IU821FO.hit_count _ _ _)
    (fun _ e => IU821FO.hit_level e) a r 1 j).mp g
  exact IU823FO.nlt ((IU821FO.small_iff E).mp hE j n) gt

#print axioms stage_bound
#print axioms dyadic_null
end IU892Transfer
