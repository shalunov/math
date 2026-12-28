// g++ -std=c++17 -O3 weighted-certificate.cpp -o weighted-certificate
// No external libraries, randomness, or floating point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

template<int n, int degree, int sweeps>
void verify(const std::array<int,n*n>& weight) {
    constexpr int width=n*n, r=width/4+1;
    int words=1;
    for(int j=0;j<degree;++j) words*=n;
    std::vector<int> lower(words,0);
    const int outer=*std::max_element(weight.begin(),weight.end());
    const int inner=*std::min_element(weight.begin(),weight.end());
    // Within a single bond all contexts are disjoint.
    // Each bond increases the maximum by at most the weight range.
    if(int64_t(sweeps)*(degree-1)*(outer-inner)+outer>=INT32_MAX)
        throw std::overflow_error("integer range");
    for(int step=1;step<=sweeps;++step) {
        int stride=1;
        for(int j=0;j<degree-1;++j,stride*=n) {
            for(int left=0;left<words;left+=stride*width) {
                for(int right=0;right<stride;++right) {
                    int* row=lower.data()+left+right;
                    std::array<int,width> cost;
                    for(int c=0;c<width;++c)
                        cost[c]=weight[c]+row[c*stride];
                    std::nth_element(cost.begin(),cost.begin()+r,cost.end());
                    const int threshold=cost[r];
                    for(int c=0;c<width;++c)
                        row[c*stride]=std::max(row[c*stride],threshold-weight[c]);
                }
            }
        }
        if(step==sweeps || (step&(step-1))==0) {
            auto pair=std::minmax_element(lower.begin(),lower.end());
            std::cout<<"n "<<n<<" step "<<step<<" zero "
                     <<std::count(lower.begin(),lower.end(),0)
                     <<" min "<<*pair.first<<" max "<<*pair.second<<std::endl;
        }
    }
    if(*std::min_element(lower.begin(),lower.end())<1)
        throw std::runtime_error("no certificate");
}

int main(){
    verify<2,3,4>({{1,0,2,1}});
    verify<3,5,30>({{14,176,169,7,189,176,56,0,115}});
    verify<4,6,64>({{14,176,169,7,189,176,56,0,115,10,165,18,22,88,133,67}});
    verify<5,9,570>({{201,454,342,680,211,109,132,512,752,178,
                      647,447,863,29,114,540,882,206,149,50,
                      240,94,311,227,213}});
}
