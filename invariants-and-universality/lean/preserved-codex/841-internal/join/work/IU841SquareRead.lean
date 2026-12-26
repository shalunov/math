import IU841IntegralLimit
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}


structure Coordinates (d : Data M) (P p t : M) : Prop where
  fst : fn (el P) (el d.C) p
  snd : fn (el P) (el d.C) t
  unique : ∀ w v x y, ap p w x → ap t w y → ap p v x → ap t v y → w = v

theorem Coordinates.transpose (c : Coordinates d P p t) : Coordinates d P t p :=
  ⟨c.snd,c.fst,fun w v x y a b e f => c.unique w v y x b a f e⟩

def across (p t U x y : M) := ∃ w, IU842.e w U ∧ IU842.G p w x ∧ IU842.G t w y

def ReadsSections (d : Data M) (p t R U f : M) :=
  fn (el d.C) d.num f ∧ ∀ x y, E x d.C → (ap f x y ↔ read R (across p t U x) y)

def Joint (d : Data M) (p t L R U a : M) :=
  d.integral d.C L (fun x => read R (across p t U x)) a

open Form in
theorem sectionsBinary (d : Data M) (p t R : M) : Binary (ReadsSections d p t R) := by
  intro α u f hu hf
  apply both (fnDef (numDef d) (param _) hf)
  apply all
  apply all
  apply imp (mem (varAt _) (param _))
  apply equiv (apDef (liftV (liftV hf)) (varAt _) (varAt _))
  apply ex
  refine both ?_ (apDef (param _) (varAt _) (varAt _))
  apply all
  apply equiv (mem (varAt _) (varAt _))
  apply ex
  apply both (mem (varAt _) (liftV (liftV (liftV (liftV (liftV hu))))))
  exact both (apDef (param _) (varAt _) (varAt _)) (apDef (param _) (varAt _) (varAt _))

open Form in
theorem jointBinary (d : Data M) (p t L R : M) : Binary (Joint d p t L R) := by
  intro α u a hu ha
  have eq (U x : M) : Joint d p t L R U x ↔
      ∃ f, ReadsSections d p t R U f ∧ Value d d.C L f x :=
    ⟨fun ⟨f,ff,ef,v⟩ => ⟨f,⟨ff,ef⟩,v⟩,fun ⟨f,⟨ff,ef⟩,v⟩ => ⟨f,ff,ef,v⟩⟩
  simp only [eq]
  apply ex
  apply both (sectionsBinary d p t R (liftV hu) (varAt _))
  apply both (numDef d (liftV ha))
  apply both
  · apply all
    exact imp (lowerImageDef d L (varAt _) (varAt _)) (leDef (varAt _) (liftV (liftV ha)))
  · apply all
    apply imp (numDef d (varAt _))
    refine imp ?_ (leDef (liftV (liftV ha)) (varAt _))
    apply all
    exact imp (lowerImageDef d L (varAt _) (varAt _)) (leDef (varAt _) (varAt _))

theorem readsUnique (z : d.ZF) {Q : M → Prop}
    (lr : d.raw R) (a : read R Q x) (b : read R Q y) : x = y := by
  obtain ⟨A,aa,ax⟩ := a
  obtain ⟨B,bb,by'⟩ := b
  obtain rfl := z.unique aa bb
  exact apUnique lr.1 ax by'

theorem ReadsSections.unique (a : ReadsSections d p t R U f) (z : d.ZF)
    (b : ReadsSections d p t R U g) : f = g := by
  apply graphExt z a.1.1 b.1.1
  intro i j
  exact ⟨fun ij => (b.2 _ _ (apTyped a.1.1 ij).1).mpr ((a.2 _ _ (apTyped a.1.1 ij).1).mp ij),
    fun ij => (a.2 _ _ (apTyped b.1.1 ij).1).mpr ((b.2 _ _ (apTyped b.1.1 ij).1).mp ij)⟩

theorem jointUnique (h : d.Inputs K)
    (r : Joint d p t L R U x) (s : Joint d p t L R U y) : x = y := by
  obtain ⟨f,ff,ef,vx⟩ := r
  obtain ⟨g,fg,eg,vy⟩ := s
  have e : f = g := graphExt h.zf ff.1 fg.1 (fun _ _ =>
    ⟨fun ij => (eg _ _ (apTyped ff.1 ij).1).mpr ((ef _ _ (apTyped ff.1 ij).1).mp ij),
     fun ij => (ef _ _ (apTyped fg.1 ij).1).mpr ((eg _ _ (apTyped fg.1 ij).1).mp ij)⟩)
  subst g
  exact h.anti vx.1 vy.1 (vx.2.2 _ vy.1 vy.2.1) (vy.2.2 _ vx.1 vx.2.1)

theorem jointExists (h : d.Inputs K) (c : Coordinates d P p t)
    (ll : d.raw L) (lr : d.raw R) (U : M) : ∃ a, Joint d p t L R U a := by
  have : Nonempty M := ⟨d.z⟩
  exact integrateSections h ll lr (across p t U) (graphBinary (by fm))
    (fun _ _ ⟨_,_,_,wy⟩ => (apTyped c.snd.1 wy).2)
end
end IU841.Link
