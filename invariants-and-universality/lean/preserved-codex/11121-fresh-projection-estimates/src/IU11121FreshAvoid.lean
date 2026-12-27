import IU11121FreshFamily
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem avoid {H : V.obj → Prop} (pr : Probability V.toSets x b μ)
    (mono : Mono V b μ) (plus : Plus V) (pref : Prefixes V L)
    (rd : Reader V x b H) (pos : ∀ a, H a → V.app μ a ≠ V.empty)
    (mU : V.Map U V.omega X) (mA : V.Map A V.omega Y) (mr : V.Map r V.omega b)
    (hU : ∀ j, V.mem j V.omega → V.Map (V.app U j) V.omega b)
    (hA : ∀ j, V.mem j V.omega → V.Map (V.app A j) V.omega b)
    (small : ∀ q, ∃ j, V.mem j V.omega ∧ ¬ V.mem q (V.app μ (V.app r j)))
    (law : ∀ j, V.mem j V.omega →
      LocalBound V x b μ (V.app U j) (V.app A j) x L (V.app μ (V.app r j)) (V.app r j))
    (safe : ∀ j, V.mem j V.omega →
      Bounded V L μ (V.app U j) (V.app A j) (V.app μ (V.app r j)) H) :
    ∃ j, V.mem j V.omega ∧ ¬ Selected V (V.app U j) (V.app A j) H := by
  obtain ⟨D,mD,env⟩ := family pr pref mU mA mr hU hA
  have top (e) (he : V.mem e b) : Cap V x e e := fun z =>
    ⟨fun hz => ⟨(V.laws.power_spec _ _).mp (pr.1.1 _ he) _ hz,hz⟩,And.right⟩
  obtain ⟨j,hj,n⟩ := rd.shrink pr mono pos mD (by
    intro q
    obtain ⟨j,hj,n⟩ := small q
    have hD := (mD.2 _ hj).1
    have hr := (mr.2 _ hj).1
    have cmp := (env j hj).compare pr mono plus pref (hU _ hj) (hA _ hj) hD hr pr.1.2.1 (law _ hj)
    exact ⟨j,hj,fun m => n ((compare_iff pr pr.1.2.1 hD hr (top _ hD) (top _ hr)).mp cmp _ m)⟩)
  exact ⟨j,hj,fun hit => n ((env _ hj).read pr.1 pref rd (hU _ hj) (hA _ hj)
    (mD.2 _ hj).1 (safe _ hj) hit)⟩

theorem below_mod_null (pr : Probability V.toSets x b μ) (mono : Mono V b μ)
    (ha : V.mem a b) (hd : V.mem d b) (hu : V.mem u b) (zero : V.app μ u = V.empty)
    (sub : ∀ z, V.mem z a → ¬V.mem z d → V.mem z u) : V.sub (V.app μ a) (V.app μ d) := by
  obtain ⟨s,hs,cs⟩ := cap_event pr.1 ha hd
  obtain ⟨t,dt⟩ := difference V.laws a d
  have ht := pr.1.2.2.1 _ _ _ ha hd dt
  have tu : V.sub t u := fun z h => sub z ((dt _).mp h).1 ((dt _).mp h).2
  have tz : V.app μ t = V.empty := V.laws.ext _ _ fun z =>
    ⟨fun h => zero ▸ mono _ _ ht hu tu _ h,fun h => (V.laws.empty_spec _ h).elim⟩
  have ad := pr.2.2.2.2.2.1 s t a hs ht
    (fun z h m => ((dt _).mp m).2 ((cs _).mp h).2)
    (fun z => by
      rw [cs,dt]
      exact ⟨fun h => (Classical.em (V.mem z d)).imp (fun m => ⟨h,m⟩) (fun m => ⟨h,m⟩),
        fun h => h.elim And.left And.left⟩)
  have eq : V.app μ a = V.app μ s := by
    rcases ad with h|h|h
    · exact h.2.symm.trans (tz.trans h.1.symm)
    · exact h.2.symm
    exact (h.2.1 tz).elim
  rw [eq]
  exact mono _ _ hs hd (fun z h => ((cs _).mp h).2)

end
end IU11121.Spectra.Recursive.Fresh
