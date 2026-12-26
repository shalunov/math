import IU822Internal

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code Budget MeasureLimits CodeChoice 
noncomputable section
universe u
variable {M : Type u} [L.Structure M]

def outside (A B : M) : Prop :=
  ∀ r, mem r B ↔ binary r ∧ ¬ mem r A

def union2 (A B U : M) : Prop :=
  ∀ r, mem r U ↔ mem r A ∨ mem r B

def meet2 (A B T : M) : Prop :=
  ∀ r, mem r T ↔ mem r A ∧ mem r B

def separates (A U V : M) : Prop :=
  openCantor U ∧ openCantor V ∧ sub A U ∧
    ∀ r, binary r → ¬mem r A → mem r V

def initPart (F i X : M) : Prop :=
  ∀ r, mem r X ↔ ∃ j B, mem j i ∧ app F j B ∧ mem r B

def initBorel (F i : M) : Prop := ∃ X, initPart F i X ∧ borel X

def initOpen (F i : M) : Prop := ∃ X, initPart F i X ∧ openCantor X

end
end IU822Internal.Fair


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb Fair Budget MeasureLimits CodeChoice 

theorem doutside (A B : α) :
    Expressible (M := M) (fun valuation => outside (valuation A) (valuation B)) :=
  dall (diff (dmem (.inr ()) (.inl B)) (dand (dbinary (.inr ())) (dnot (dmem (.inr ()) (.inl A)))))

theorem dunion2 (A B U : α) :
    Expressible (M := M) (fun valuation => union2 (valuation A) (valuation B) (valuation U)) :=
  dall (diff (dmem (.inr ()) (.inl U)) (dor (dmem (.inr ()) (.inl A)) (dmem (.inr ()) (.inl B))))

theorem dmeet2 (A B T : α) :
    Expressible (M := M) (fun valuation => meet2 (valuation A) (valuation B) (valuation T)) :=
  dall (diff (dmem (.inr ()) (.inl T)) (dand (dmem (.inr ()) (.inl A)) (dmem (.inr ()) (.inl B))))

theorem dseparates (A U V : α) :
    Expressible (M := M) (fun valuation => separates (valuation A) (valuation U) (valuation V)) :=
  dand (dopenCantor U) (dand (dopenCantor V) (dand (dsub A U) (dall (dimp (dbinary (.inr ())) (dimp (dnot (dmem (.inr ()) (.inl A))) (dmem (.inr ()) (.inl V)))))))

theorem dinitPart (F i X : α) :
    Expressible (M := M) (fun valuation => initPart (valuation F) (valuation i) (valuation X)) :=
  dall (diff (dmem (.inr ()) (.inl X)) (dex (dex (dand (dmem (.inl (.inr ())) (.inl (.inl (.inl i)))) (dand (dapp (.inl (.inl (.inl F))) (.inl (.inr ())) (.inr ())) (dmem (.inl (.inl (.inr ()))) (.inr ())))))))

theorem dinitBorel (F i : α) :
    Expressible (M := M) (fun valuation => initBorel (valuation F) (valuation i)) :=
  dex (dand (dinitPart (.inl F) (.inl i) (.inr ())) (dborel (.inr ())))

theorem dinitOpen (F i : α) :
    Expressible (M := M) (fun valuation => initOpen (valuation F) (valuation i)) :=
  dex (dand (dinitPart (.inl F) (.inl i) (.inr ())) (dopenCantor (.inr ())))

end IU822Internal.Code

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code Budget MeasureLimits CodeChoice 
noncomputable section
universe u
variable {M : Type u} [L.Structure M]


theorem open_union {A B U : M} (ha : openCantor A) (hb : openCantor B)
    (hu : union2 A B U) : openCantor U := by
  refine ⟨fun r hr => ((hu r).mp hr).elim (ha.1 r) (hb.1 r),?_⟩
  intro r hr
  rcases (hu r).mp hr with hm|hm
  · obtain ⟨n,hn,hf⟩ := ha.2 r hm
    exact ⟨n,hn,fun x hx he => (hu x).mpr (.inl (hf x hx he))⟩
  · obtain ⟨n,hn,hf⟩ := hb.2 r hm
    exact ⟨n,hn,fun x hx he => (hu x).mpr (.inr (hf x hx he))⟩

theorem union_open_exists (h : M ⊨ zf) {F D : M} (hf : sequenceIn F D)
    (ho : ∀ i A, nat i → app F i A → openCantor A) :
    ∃ U, unionOf F U ∧ openCantor U := by
  obtain ⟨U,_,hu⟩ := zf_borel_union h hf (fun i A hi ha => (ho i A hi ha).borel h)
  exact ⟨U,hu,Survival.error_open ho hu⟩

theorem empty_open {o : M} (ho : zero o) : openCantor o :=
  ⟨fun r hr => (ho r hr).elim,fun r hr => (ho r hr).elim⟩

theorem complement_open (h : M ⊨ zf) {A : M} (ha : closedCantor A) :
    ∃ B, outside A B ∧ openCantor B := by
  obtain ⟨C,hC⟩ := zf_binaryCarrier h
  have hd : (Set.univ : Set M).Definable₁ L {r | ¬mem r A} :=
    parameters (M := M) (n := 1) (k := 1)
      (dnot (dmem (α := Fin 1 ⊕ Fin 1) (.inr 0) (.inl 0))) ![A]
  obtain ⟨B,hB⟩ := zf_separation h C hd
  have he : outside A B := fun r => (hB r).trans (and_congr (hC r) Iff.rfl)
  refine ⟨B,he,fun r hr => ((he r).mp hr).1,?_⟩
  intro r hr
  obtain ⟨hbr,hnr⟩ := (he r).mp hr
  obtain ⟨n,hn,hmiss⟩ := ha.2 r hbr hnr
  exact ⟨n,hn,fun x hx hxr => (he x).mpr ⟨hx,hmiss x hx hxr⟩⟩

theorem complement_closed (h : M ⊨ zf) {U : M} (hu : openCantor U) :
    ∃ K, outside U K ∧ closedCantor K := by
  obtain ⟨K,hK,he⟩ := zf_borel_complement h (hu.borel h)
  refine ⟨K,he,hK.1,?_⟩
  intro r hr hm
  have hru := Classical.byContradiction fun hn => hm ((he r).mpr ⟨hr,hn⟩)
  obtain ⟨n,hn,hne⟩ := hu.2 r hru
  exact ⟨n,hn,fun x hx hxr hk => ((he x).mp hk).2 (hne x hx hxr)⟩

theorem union_borel_exists (h : M ⊨ zf) {X Y : M} (hx : borel X) (hy : borel Y) :
    ∃ Z, borel Z ∧ union2 X Y Z := by
  obtain ⟨e,he⟩ := zf_empty h
  obtain ⟨o,ho⟩ := zf_succ h e
  obtain ⟨F,D,hf,hb,hp⟩ := Maximal.pad_sequence h he ho hx hy
  obtain ⟨Z,hz,hu⟩ := zf_borel_union h hf hb
  exact ⟨Z,hz,Maximal.pad_union h he ho hp hu⟩

theorem init_empty {o : M} (F : M) (ho : zero o) : initPart F o o := by
  intro r
  exact ⟨fun hr => (ho r hr).elim,fun ⟨j,_,hj,_⟩ => (ho j hj).elim⟩

theorem init_borel (h : M ⊨ zf) {F D : M} (hf : sequenceIn F D)
    (hb : ∀ i A, nat i → app F i A → borel A) :
    ∀ i, nat i → ∃ X, initPart F i X ∧ borel X := by
  have hd : (Set.univ : Set M).Definable₁ L {i | initBorel F i} :=
    parameters (M := M) (n := 1) (k := 1)
      (dinitBorel (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![F]
  refine zf_induction h hd (fun o ho => ⟨o,init_empty F ho,zf_borel_empty h ho⟩) ?_
  rintro i j hi ⟨X,hx,hxb⟩ hij
  obtain ⟨Y,hy⟩ := read hf hi
  obtain ⟨Z,hz,hu⟩ := union_borel_exists h hxb (hb i Y hi hy)
  exact ⟨Z,portion.step hf hij hx hy hu,hz⟩

end
end IU822Internal.Fair
