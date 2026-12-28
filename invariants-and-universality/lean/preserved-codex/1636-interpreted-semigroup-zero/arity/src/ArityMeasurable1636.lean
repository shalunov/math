import ArityImage1636

/-! Generation by cylinders gives measurability against all Borel
subsets of the internal Cantor space. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {G X Y M I : Obj U}

def OutputSigma {U : Ultra A} (N : Obj U) :=
  SigmaOn (reals U) N ∧ ∀ n ∈ naturals U, ∀ S, Cut (reals U) S (fun y => n ∈ y) → S ∈ N

def OutputBorel {U : Ultra A} (B : Obj U) :=
  Sub B (reals U) ∧ ∀ N, OutputSigma N → B ∈ N

def TupleMeasurable {U : Ultra A} (I X G : Obj U) :=
  Arr G X (reals U) ∧ ∀ B, OutputBorel B → ∃ T, Pull G X B T ∧ TupleBorel I X T

theorem Pull.value {B T x y : Obj U} (h : Pull G X B T)
    (a : Arr G X Y) (e : Edge G x y) : x ∈ T ↔ y ∈ B := by
  rw [h x,and_iff_right (a.bounds e).1]
  exact ⟨fun ⟨_,hy,ey⟩ => a.unique ey e ▸ hy,fun hy => ⟨_,hy,e⟩⟩

theorem push_set (G X Y M : Obj U) :
    ∃ N : Obj U, ∀ B, B ∈ N ↔ Sub B Y ∧ ∃ T ∈ M, Pull G X B T := by
  obtain ⟨g,rfl⟩ := onto U G
  obtain ⟨x,rfl⟩ := onto U X
  obtain ⟨y,rfl⟩ := onto U Y
  obtain ⟨m,rfl⟩ := onto U M
  obtain ⟨N,hN⟩ := Local.cut (S := fun V B => ∃ T ∈ obj V m, Pull (obj V g) (obj V x) B T)
    (fun b => Local.ex fun t => ((SectionName.raw t).belongs (.raw m)).and
      ((SectionName.raw g).pull (.raw x) (.raw b) (.raw t))) (powerName y)
  exact ⟨obj U N,fun B => by rw [hN,← power_obj,mem_power]⟩

theorem push_sigma (a : Arr G X Y) (h : SigmaOn X M)
    {N : Obj U} (e : ∀ B, B ∈ N ↔ Sub B Y ∧ ∃ T ∈ M, Pull G X B T) :
    SigmaOn Y N := by
  refine ⟨fun B hb => (mem_power U ..).mpr ((e B).mp hb).1, (e _).mpr ?_,
    (e _).mpr ?_,?_,?_⟩
  · refine ⟨fun z hz => (not_null U z hz).elim,_,h.2.1,fun z => ?_⟩
    exact iff_of_false (not_null U z) fun ⟨_,w,hw,_⟩ => not_null U w hw
  · refine ⟨fun _ hz => hz,_,h.2.2.1,fun z => ?_⟩
    exact ⟨fun hz => ⟨hz,a.value hz⟩,And.left⟩
  · intro B hb C hc
    obtain ⟨_,T,ht,p⟩ := (e B).mp hb
    obtain ⟨R,r⟩ := pull_exists G X C
    refine (e C).mpr ⟨fun z hz => ((hc z).mp hz).1,R,h.2.2.2.1 T ht R ?_,r⟩
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨y,hy,ey⟩ := a.value hx
      rw [r.value a ey,hc,and_iff_right hy,and_iff_right hx]
      exact not_congr (p.value a ey).symm
    · rw [r x];exact iff_of_false (fun q => hx q.1) (fun q => hx q.1)
  · intro D ld sd C hc
    obtain ⟨H,ah,ph⟩ := pull_graph G X Y
    have sub : Sub D (power Y) := fun b hb => (mem_power U ..).mpr ((e _).mp (sd b hb)).1
    obtain ⟨E,le,ee⟩ := ld.image sub ah
    have sm : Sub E M := by
      intro T ht
      obtain ⟨B,hb,eb⟩ := (ee _).mp ht
      obtain ⟨_,R,hr,pr⟩ := (e _).mp (sd B hb)
      have eq : T = R := ext U fun z => (ph B T eb z).trans (pr z).symm
      exact eq.symm ▸ hr
    obtain ⟨R,r⟩ := pull_exists G X C
    refine (e C).mpr ⟨fun z hz => ((hc z).mp hz).1,R,h.2.2.2.2 E le sm R ?_,r⟩
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨y,hy,ey⟩ := a.value hx
      rw [r.value a ey,hc,and_iff_right hy,and_iff_right hx]
      constructor
      · rintro ⟨B,hb,hyb⟩
        obtain ⟨T,_,eb⟩ := ah.value (sub B hb)
        exact ⟨_,(ee T).mpr ⟨B,hb,eb⟩,((ph B T eb).value a ey).mpr hyb⟩
      · rintro ⟨T,ht,hxt⟩
        obtain ⟨B,hb,eb⟩ := (ee _).mp ht
        exact ⟨B,hb,((ph B T eb).value a ey).mp hxt⟩
    · rw [r x];exact iff_of_false (fun q => hx q.1) (fun q => hx q.1)

theorem TupleMap.measurable (h : TupleMap I X G) : TupleMeasurable I X G := by
  refine ⟨h.1,fun B hb => ?_⟩
  obtain ⟨T,p⟩ := pull_exists G X B
  refine ⟨_,p,fun z hz => ((p z).mp hz).1,fun M hm => ?_⟩
  obtain ⟨N,e⟩ := push_set G X (reals U) M
  have out : OutputSigma N := by
    refine ⟨push_sigma h.1 hm.1 e,fun n hn S hs => (e S).mpr ?_⟩
    obtain ⟨R,r,b⟩ := h.2 n hn
    refine ⟨fun z hz => ((hs z).mp hz).1,R,b.2 M hm,fun x => ?_⟩
    rw [r x]
    refine and_congr_right fun _ => ?_
    exact ⟨fun ⟨y,ey,hy⟩ => ⟨y,(hs y).mpr ⟨(h.1.bounds ey).2,hy⟩,ey⟩,
      fun ⟨y,hy,ey⟩ => ⟨y,ey,((hs y).mp hy).2⟩⟩
  obtain ⟨_,R,hr,q⟩ := (e B).mp (hb.2 N out)
  have eq : R = T := ext U fun z => (q z).trans (p z).symm
  exact eq ▸ hr
end IU.Model1636.Extension
