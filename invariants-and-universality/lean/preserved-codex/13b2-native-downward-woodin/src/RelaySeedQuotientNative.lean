import RelaySeedFactorNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X Y j D z F : V.obj}

def modSeed (V : ZFCModel.{0}) (D F f g : V.obj) (eq : Bool) :=
  ∃ C, V.mem C F ∧ ∀ x, V.mem x C ↔ V.mem x D ∧
    testAt V eq (V.app f x) (V.app g x)

/-- The bounded ultrapower is represented by the actual image of the
factor table. Its equality and membership are the original mod-seed
relations, not stipulated semantics after a change of carrier. -/
theorem bounded_seed_quotient (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    {A H : V.obj} (PD : V.mem (V.power D) X) (aX : V.mem A X)
    (stock : ∀ f, V.mem f H → V.mem f X ∧ V.Map f D A)
    (seed : V.mem z (V.app j D)) (uf : SeedSection V j D z F) :
    ∃ Q J, V.Map J H Q ∧ V.Onto J H Q ∧
      (∀ f g, V.mem f H → V.mem g H → ∀ eq,
        modSeed V D F f g eq ↔ testAt V eq (V.app J f) (V.app J g)) ∧
      (∀ B, V.sub B Q → (∃ x, V.mem x B) →
        ∃ x, V.mem x B ∧ ∀ y, V.mem y B → ¬V.mem y x) := by
  have dX := tx _ PD _ ((V.laws.power_spec _ _).mpr (fun _ h => h))
  obtain ⟨J,jm,jp⟩ := seed_factor_table e tx ty dX aX stock seed
  obtain ⟨Q,q⟩ := V.cut (V.app j A) (push H (V.env J))
    (fun s => ∃ f, V.mem f (s 1) ∧ V.atPair (s 2) f (s 0)) (by sets16410)
  change ∀ x, V.mem x Q ↔ V.mem x (V.app j A) ∧ ∃ f, V.mem f H ∧ V.atPair J f x at q
  have mapQ : V.Map J H Q := ⟨jm.1,fun f fh =>
    ⟨(q _).mpr ⟨(jm.2 _ fh).1,f,fh,(jm.2 _ fh).2⟩,(jm.2 _ fh).2⟩⟩
  refine ⟨Q,J,mapQ,?_ ,?_ ,?_⟩
  · intro x qx
    obtain ⟨_,f,fh,t⟩ := (q _).mp qx
    exact ⟨f,fh,map_at jm t⟩
  · intro f g fh gh eq
    obtain ⟨fX,ff⟩ := stock _ fh
    obtain ⟨gX,gg⟩ := stock _ gh
    obtain ⟨C,c,test⟩ := factor_truth_seed e tx ty PD aX fX gX ff gg seed uf (jp _ fh) (jp _ gh) eq
    refine ⟨?_,fun t => ⟨C,test.mpr t,c⟩⟩
    rintro ⟨B,b,h⟩
    have eqBC := V.laws.ext B C (fun x => (h x).trans (c x).symm)
    exact test.mp (eqBC ▸ b)
  · intro B _ h
    obtain ⟨x,xB⟩ := h
    obtain ⟨u,uB,m⟩ := V.laws.foundation B (fun eq => V.laws.empty_spec _ (eq ▸ xB))
    exact ⟨u,uB,fun y yB t => m y t yB⟩

theorem full_seed_function_stock (tx : V.isTrans X)
    {A P : V.obj} (p : V.Product D A P) (PX : V.mem (V.power P) X) :
    ∃ H, (∀ f, V.mem f H ↔ V.Map f D A) ∧
      ∀ f, V.mem f H → V.mem f X := by
  obtain ⟨H,h⟩ := V.cut (V.power P) (push D (V.env A))
    (fun s => LevyGraph V (s 0) (s 1) (s 2)) (by unfold LevyGraph; sets16410)
  change ∀ f, V.mem f H ↔ V.mem f (V.power P) ∧ LevyGraph V f D A at h
  refine ⟨H,fun f => (h _).trans ⟨fun z => z.2.map,?_⟩,fun f hf => tx _ PX _ ((h _).mp hf).1⟩
  intro m
  have g := LevyGraph.of_map m
  refine ⟨(V.laws.power_spec _ _).mpr ?_,g⟩
  intro x xf
  exact (p _).mpr (g.1 _ xf)

theorem seed_existential_witness
    {A S H : V.obj} (stock : ∀ f, V.mem f H ↔ V.Map f D A)
    (up : ∀ B C, V.mem B F → V.sub B C → V.sub C D → V.mem C F)
    (a₀ : ∃ a, V.mem a A) :
    (∃ B, V.mem B F ∧ (∀ i, V.mem i B ↔ V.mem i D ∧ ∃ a, V.mem a A ∧ V.atPair S i a)) ↔
    ∃ f C, V.mem f H ∧ V.mem C F ∧
      ∀ i, V.mem i C ↔ V.mem i D ∧ V.atPair S i (V.app f i) := by
  classical
  constructor
  · rintro ⟨B,b,h⟩
    obtain ⟨a,aA⟩ := a₀
    obtain ⟨R,r⟩ := V.relate D A (push B (V.env S))
      (fun s => V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) (by sets16410)
    change V.Rel D A R (fun i a => V.mem i B → V.atPair S i a) at r
    obtain ⟨f,m,t⟩ := select r (by
      intro i _
      by_cases q : V.mem i B
      · obtain ⟨_,x,xA,p⟩ := (h _).mp q
        exact ⟨x,xA,fun _ => p⟩
      · exact ⟨a,aA,fun p => (q p).elim⟩)
    obtain ⟨C,c⟩ := V.cut D (push S (V.env f))
      (fun s => ∃ a, V.atPair (s 2) (s 0) a ∧ V.atPair (s 1) (s 0) a) (by sets16410)
    have cc (i) : V.mem i C ↔ V.mem i D ∧ V.atPair S i (V.app f i) :=
      (c _).trans (and_congr_right fun hi =>
        ⟨fun ⟨a,p,q⟩ => (map_at m p).symm ▸ q,
          fun q => ⟨_,(m.2 _ hi).2,q⟩⟩)
    have sub : V.sub B C := fun i ib =>
      (cc _).mpr ⟨((h _).mp ib).1,t _ ((h _).mp ib).1 ib⟩
    exact ⟨f,C,(stock _).mpr m,up _ _ b sub (fun _ h => ((cc _).mp h).1),cc⟩
  · rintro ⟨f,C,fH,cF,h⟩
    have m := (stock _).mp fH
    obtain ⟨B,b⟩ := V.cut D (push A (V.env S))
      (fun s => ∃ a, V.mem a (s 1) ∧ V.atPair (s 2) (s 0) a) (by sets16410)
    have sub : V.sub C B := by
      intro i hC
      obtain ⟨iD,e⟩ := (h _).mp hC
      exact (b _).mpr ⟨iD,_,(m.2 _ iD).1,e⟩
    exact ⟨B,up _ _ cF sub (fun _ x => ((b _).mp x).1),b⟩

end IU13B2.Dyadic.InternalTree.Loom
