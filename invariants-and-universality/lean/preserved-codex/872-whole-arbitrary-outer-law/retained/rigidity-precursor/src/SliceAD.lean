import SlicePlay
namespace IU872.ZF.To823
open IU823FO
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

theorem determinacy : IU823FO.AD (face z) := by
  intro W hw
  have sub : z.ops.Sub W (z.model.prod (z.model.space z.ops.N z.ops.N)
      (z.model.space z.ops.N z.ops.N)) := by
    intro t ht
    obtain ⟨p,q,x,y,hx,hy,rfl⟩ := hw t ht
    exact z.model.op_mem.mpr ⟨graph_fun z hx,graph_fun z hy⟩
  rcases z.rounds W sub with ⟨s,hs,win⟩|⟨s,hs,win⟩
  · refine .inl ⟨policy false s,policy_inside (M:=face z) false s,?_⟩
    rintro p q ⟨x,hx⟩ ⟨y,hy⟩ h
    refine ⟨fun _ => trivial,fun _ => ⟨_,⟨x,y,hx,hy,rfl⟩,?_⟩⟩
    apply win x (graph_fun z hx) y (graph_fun z hy)
    intro i hi
    let n : N (face z) := ⟨i,hi⟩
    obtain ⟨v,e,d⟩ := play_policy z hs hx hy n
    have t : p n = v := (by simpa only [↓reduceIte] using h n : p n = policy false s (cp n (history p q n))).trans e
    exact ⟨v.v,(graph_app z hx n _).mpr (congrArg N.v t.symm),d⟩
  · refine .inr ⟨policy true s,policy_inside (M:=face z) true s,?_⟩
    rintro p q ⟨x,hx⟩ ⟨y,hy⟩ h
    refine ⟨?_,False.elim⟩
    rintro ⟨_,⟨x',y',gx,gy,rfl⟩,ht⟩
    obtain rfl := hx.eq gx
    obtain rfl := hy.eq gy
    refine win x (graph_fun z hx) y (graph_fun z hy) ?_ ht
    intro i hi
    let n : N (face z) := ⟨i,hi⟩
    obtain ⟨v,e,d⟩ := play_policy z hs hx hy n
    have t : q n = v := (by simpa only [↓reduceIte] using h n : q n = policy true s (cp (cp n (history p q n)) (p n))).trans e
    exact ⟨v.v,(graph_app z hy n _).mpr (congrArg N.v t.symm),d⟩

end
end IU872.ZF.To823
