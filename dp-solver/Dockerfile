FROM docker.io/nvidia/cuda:12.8.1-devel-ubuntu24.04 AS build
WORKDIR /src
COPY cluster_bench_cpu.cpp cluster_tensor_cuda.cu canonical_cuda.cu ./
RUN g++ -O3 -std=c++20 -mbmi2 -mpopcnt -fopenmp -pthread cluster_bench_cpu.cpp -o cluster_bench_cpu && \
    nvcc -O3 -std=c++20 -gencode arch=compute_90,code=sm_90 cluster_tensor_cuda.cu -o cluster_tensor_cuda && \
    nvcc -O3 -std=c++20 -gencode arch=compute_90,code=sm_90 -Xcompiler -pthread canonical_cuda.cu -o canonical_cuda && \
    cp -L "$(g++ -print-file-name=libgomp.so.1)" /usr/local/lib/libgomp.so.1

FROM docker.io/nvidia/cuda:12.8.1-base-ubuntu24.04
COPY --from=build /usr/local/lib/libgomp.so.1 /usr/local/lib/libgomp.so.1
COPY --from=build /src/cluster_bench_cpu /usr/local/bin/cluster_bench_cpu
COPY --from=build /src/cluster_tensor_cuda /usr/local/bin/cluster_tensor_cuda
COPY --from=build /src/canonical_cuda /usr/local/bin/canonical_cuda
RUN ldconfig
